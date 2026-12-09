#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <math.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/shm.h>
#include <sys/msg.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "ipc.h"

#define TICK_NS 10000000ULL
#define ACCESS_NS 100ULL
#define SAFETY_ALARM_SECONDS 15

struct PCB {
    int occupied;
    pid_t pid;
    int simulatedPid;
    unsigned long long startTime;
    int blocked;
    unsigned long long eventWait;
    int pageTable[PAGE_COUNT];
};

struct FrameTable {
    int occupied, owner, page, dirtyBit;
    unsigned long long lastUsed;
};

static volatile sig_atomic_t stopRequested = 0;
static FILE *logFile = NULL;

static void signalHandler(int sig)
{
    stopRequested = sig;
}


static void logOSS(const char *fmt, ...)
{
    va_list args, copy;
    va_start(args, fmt);
    va_copy(copy, args);
    vprintf(fmt, args);
    if (logFile) vfprintf(logFile, fmt, copy);
    va_end(copy);
    va_end(args);
    fflush(stdout);
    if (logFile) fflush(logFile);
}

static unsigned long long clockValue(const struct Clock *c)
{
    return (unsigned long long)c->seconds * BILLION + c->nanoseconds;
}

static void incrementClock(struct Clock *c, unsigned long long ns)
{
    unsigned long long now = clockValue(c) + ns;
    c->seconds = (unsigned int)(now / BILLION);
    c->nanoseconds = (unsigned int)(now % BILLION);
}

static int parseNumber(const char *s, double low, double high, double *out)
{
    char *end;
    errno = 0;
    double x = strtod(s, &end);
    if (errno || end == s || *end || !isfinite(x) || x < low || x > high)
        return -1;
    *out = x;
    return 0;
}

static void printHelp(const char *name)
{
    printf("Usage: %s [-h] [-n proc] [-s simul] [-t seconds] "
           "[-i seconds] [-f logfile] [-v|-q]\n", name);
    printf("Defaults: -n 1 -s 1 -t 1 -i 0.1 -f log.txt\n");
    printf("Stage 3: one worker, memory requests and immediate grants.\n");
    printf("-t sets the test lifetime exactly; -n, -s, -i, -v and -q are reserved.\n");
}

/* Initialize invalid page mappings and unowned physical frames. */
static void clearPCB(struct PCB *pcb)
{
    *pcb = (struct PCB){0};
    for (int page = 0; page < PAGE_COUNT; ++page)
        pcb->pageTable[page] = -1;
}

static void clearFrame(struct FrameTable *frame)
{
    *frame = (struct FrameTable){ .owner = -1, .page = -1 };
}

static int verifyEmptyMemory(const struct PCB table[],
                             const struct FrameTable frames[])
{
    for (int p = 0; p < MAX_PROCESSES; ++p)
        for (int page = 0; page < PAGE_COUNT; ++page)
            if (table[p].pageTable[page] != -1) return -1;
    for (int f = 0; f < FRAME_COUNT; ++f)
        if (frames[f].occupied || frames[f].owner != -1 ||
            frames[f].page != -1 || frames[f].dirtyBit || frames[f].lastUsed)
            return -1;
    return 0;
}

static int sendMessage(int q, pid_t pid, int status, int address, int write)
{
    struct Message m = { .mtype = (long)pid, .sender = getpid(),
                         .status = status, .address = address, .write = write };
    while (!stopRequested) {
        if (msgsnd(q, &m, MESSAGE_SIZE, 0) == 0) return 0;
        if (errno != EINTR) return -1;
    }
    errno = EINTR;
    return -1;
}

/* Poll for a reply so a failed exec or dead child does not hang OSS.
 * A child reaped here is no longer eligible for cleanup's kill(). */
static int receiveReply(int q, pid_t expected, pid_t *child,
                        int *childStatus, struct Message *m)
{
    while (!stopRequested) {
        errno = 0;
        ssize_t n = msgrcv(q, m, MESSAGE_SIZE, (long)getpid(), IPC_NOWAIT);
        if (n == (ssize_t)MESSAGE_SIZE && m->sender == expected) return 0;
        if (errno == EINTR) continue;
        int empty = n == -1 && errno == ENOMSG;
#ifdef __CYGWIN__

        if (errno == 0 && (unsigned long long)n == 4294967295ULL)
            empty = 1;
        if (errno == 0 && n == -1) empty = 1;
#endif
        if (!empty) { if (n >= 0 || !errno) errno = EPROTO; return -1; }
        if (*child <= 0) { errno = ECHILD; return -1; }
        pid_t waited = waitpid(*child, childStatus, WNOHANG);
        if (waited == -1) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (waited == *child) {
            *child = -1;
            /* Check the queue once more: the last reply may precede exit. */
            continue;
        }
        struct timespec pause = { .tv_nsec = 1000000L };
        if (nanosleep(&pause, NULL) == -1 && errno != EINTR) return -1;
    }
    errno = EINTR;
    return -1;
}

int main(int argc, char **argv)
{
    int totalWorkers = 1, maxSimultaneous = 1, option;
    double maxWorkerTime = 1.0, launchInterval = 0.1, value;
    const char *filename = "log.txt";

    while ((option = getopt(argc, argv, "hn:s:t:i:f:vq")) != -1) {
        switch (option) {
        case 'h': printHelp(argv[0]); return 0;
        case 'n': case 's':
            if (parseNumber(optarg, 1, 1000000, &value) ||
                value != (double)(int)value) goto badOptions;
            if (option == 'n') totalWorkers = (int)value;
            else maxSimultaneous = (int)value;
            break;
        case 't':
            if (parseNumber(optarg, 0, 3600, &maxWorkerTime)) goto badOptions;
            break;
        case 'i':
            if (parseNumber(optarg, 0, 3600, &launchInterval)) goto badOptions;
            break;
        case 'f': filename = optarg; break;
        case 'v': case 'q': break;
        default: goto badOptions;
        }
    }
    if (optind != argc) goto badOptions;
   
    int limited = totalWorkers != 1 || maxSimultaneous != 1;
    totalWorkers = maxSimultaneous = 1;
    struct PCB table[MAX_PROCESSES];
    struct FrameTable frames[FRAME_COUNT];
    for (int p = 0; p < MAX_PROCESSES; ++p) clearPCB(&table[p]);
    for (int f = 0; f < FRAME_COUNT; ++f) clearFrame(&frames[f]);
    struct Clock *clock = (void *)-1;
    int shmid = -1, msgid = -1, failed = 0;
    pid_t child = -1;
    int childStatus = 0, launched = 0, completed = 0;
    unsigned long long requests = 0, reads = 0, writes = 0, grants = 0;
    unsigned long long lifetime = (unsigned long long)(maxWorkerTime * BILLION);
    struct sigaction sa = {0};
    sa.sa_handler = signalHandler;
    if (sigemptyset(&sa.sa_mask) == -1 ||
        sigaction(SIGINT, &sa, NULL) == -1 ||
        sigaction(SIGTERM, &sa, NULL) == -1 ||
        sigaction(SIGALRM, &sa, NULL) == -1) {
        perror("sigaction");
        return 1;
    }

    logFile = fopen(filename, "w");
    if (!logFile) { perror("fopen"); return 1; }
    logOSS("OSS starting PID:%ld -n %d -s %d -t %.3f -i %.3f\n",
           (long)getpid(), totalWorkers, maxSimultaneous,
           maxWorkerTime, launchInterval);
    logOSS("OSS: Assignment 6 Stage 3\n");
    if (limited) logOSS("OSS: Stage 3 limiting execution to one worker\n");
    alarm(SAFETY_ALARM_SECONDS);

    /* Allocate and attach the shared simulated clock. */
    shmid = shmget(IPC_PRIVATE, sizeof(struct Clock), IPC_CREAT | 0600);
    if (shmid == -1) { perror("shmget"); failed = 1; goto cleanup; }
    logOSS("OSS: Shared memory ID %d created\n", shmid);
    clock = shmat(shmid, NULL, 0);
    if (clock == (void *)-1) { perror("shmat"); failed = 1; goto cleanup; }

    *clock = (struct Clock){0};
    logOSS("OSS: Initial clock %u:%09u\n", clock->seconds, clock->nanoseconds);
    if (stopRequested) goto cleanup;
    msgid = msgget(IPC_PRIVATE, IPC_CREAT | 0600);
    if (msgid == -1) { perror("msgget"); failed = 1; goto cleanup; }
    logOSS("OSS: Message queue ID %d created\n", msgid);

    char id[32];
    snprintf(id, sizeof(id), "%d", shmid);
    if (setenv(SHM_ENV, id, 1) == -1) { perror("setenv"); failed = 1; goto cleanup; }
    snprintf(id, sizeof(id), "%d", msgid);
    if (setenv(MSG_ENV, id, 1) == -1) { perror("setenv"); failed = 1; goto cleanup; }
    if (verifyEmptyMemory(table, frames) == -1) { failed = 1; goto cleanup; }
    logOSS("OSS: Initialized %d PCBs, %d pages per PCB, %d free frames\n",
           MAX_PROCESSES, PAGE_COUNT, FRAME_COUNT);
    char durationText[32];
    snprintf(durationText, sizeof(durationText), "%llu", lifetime);
    if (fflush(NULL) == EOF) { failed = 1; goto cleanup; }
    if (stopRequested) goto cleanup;
    child = fork();
    if (child == -1) { perror("fork"); failed = 1; goto cleanup; }
    if (child == 0) {
        if (shmdt(clock) == -1) { perror("child shmdt"); _exit(1); }
        execl("./user_proc", "./user_proc", durationText, (char *)NULL);
        perror("execl user_proc");
        _exit(1);
    }
    pid_t expected = child;
    ++launched;
    table[0].occupied = 1;
    table[0].pid = child;
    table[0].simulatedPid = 1;
    table[0].startTime = clockValue(clock);
    struct Message reply = {0};
    if (receiveReply(msgid, expected, &child, &childStatus, &reply) == -1) {
        perror("OSS READY"); failed = 1; goto cleanup;
    }
    if (reply.status != READY || reply.observedTime != clockValue(clock)) {
        logOSS("OSS: Invalid READY response\n"); failed = 1; goto cleanup;
    }
    logOSS("OSS: P1 PID %ld READY; lifetime %llu ns; clock %llu ns\n",
           (long)expected, lifetime, reply.observedTime);
    logOSS("P1 page table: [");
    for (int page = 0; page < PAGE_COUNT; ++page) logOSS(" %d", table[0].pageTable[page]);
    logOSS(" ]\n");

    for (;;) {
        if (sendMessage(msgid, expected, DISPATCH, -1, 0) == -1 ||
            receiveReply(msgid, expected, &child, &childStatus, &reply) == -1) {
            perror("OSS dispatch exchange"); failed = 1; goto cleanup;
        }
        unsigned long long now = clockValue(clock);
        if (reply.observedTime != now) {
            logOSS("OSS: Shared clock mismatch\n"); failed = 1; goto cleanup;
        }
        int expired = now - table[0].startTime >= lifetime;
        if (expired && reply.status == TERMINATED) {
            logOSS("OSS: P1 TERMINATED at %u:%09u\n", clock->seconds, clock->nanoseconds);
            break;
        }
        if (expired || reply.status != REQUEST) {
            logOSS("OSS: Unexpected lifetime response\n"); failed = 1; goto cleanup;
        }
        if (reply.address < 0 || reply.address >= ADDRESS_LIMIT ||
            (reply.write != 0 && reply.write != 1)) {
            logOSS("OSS: Invalid memory request\n"); failed = 1; goto cleanup;
        }

        int page = reply.address / PAGE_SIZE;
        int offset = reply.address % PAGE_SIZE;
        ++requests;
        if (reply.write) ++writes;
        else ++reads;
        logOSS("OSS: P1 requesting %s of address %d (page %d, offset %d) at %u:%09u\n",
               reply.write ? "write" : "read", reply.address, page, offset,
               clock->seconds, clock->nanoseconds);

        /* Model a provisional 100 ns access; no frame lookup yet. */
        incrementClock(clock, ACCESS_NS);
        if (sendMessage(msgid, expected, GRANTED, reply.address, reply.write) == -1) {
            perror("OSS GRANTED"); failed = 1; goto cleanup;
        }
        ++grants;
        logOSS("OSS: P1 granted %s of address %d at %u:%09u\n",
               reply.write ? "write" : "read", reply.address,
               clock->seconds, clock->nanoseconds);
        incrementClock(clock, TICK_NS);
    }
    if (child > 0) {
        pid_t waited;
        do { waited = waitpid(child, &childStatus, 0); }
        while (waited == -1 && errno == EINTR && !stopRequested);
        if (waited != child) { perror("waitpid"); failed = 1; goto cleanup; }
        child = -1;
    }
    if (!WIFEXITED(childStatus) || WEXITSTATUS(childStatus) != 0) {
        logOSS("OSS: Worker exit failure\n"); failed = 1; goto cleanup;
    }
    clearPCB(&table[0]);
    ++completed;
    if (verifyEmptyMemory(table, frames) == -1 || table[0].occupied) {
        failed = 1; goto cleanup;
    }
    logOSS("OSS: P1 PCB cleared; all %d frames remain free\n", FRAME_COUNT);

cleanup:
    /* Remove queue, terminate/reap any remaining child, then remove clock. */
    if (msgid != -1) {
        if (msgctl(msgid, IPC_RMID, NULL) == -1) {
            perror("msgctl IPC_RMID"); failed = 1;
        } else logOSS("OSS: Message queue ID %d removed\n", msgid);
    }
    if (child > 0) {
        if (kill(child, SIGKILL) == -1 && errno != ESRCH) {
            perror("kill"); failed = 1;
        }
        pid_t waited;
        do { waited = waitpid(child, NULL, 0); } while (waited == -1 && errno == EINTR);
        if (waited == -1 && errno != ECHILD) { perror("waitpid cleanup"); failed = 1; }
    }
    alarm(0);
    if (stopRequested) logOSS("OSS: Shutdown requested by signal %d\n", stopRequested);
    if (clock != (void *)-1 && shmdt(clock) == -1) {
        perror("shmdt"); failed = 1;
    }
    if (shmid != -1) {
        if (shmctl(shmid, IPC_RMID, NULL) == -1) {
            perror("shmctl IPC_RMID"); failed = 1;
        } else {
            logOSS("OSS: Shared memory ID %d removed\n", shmid);
        }
    }
    logOSS("Workers launched: %d\n", launched);
    logOSS("Workers completed normally: %d\n", completed);
    logOSS("Total memory requests: %llu\n", requests);
    logOSS("Total reads: %llu\n", reads);
    logOSS("Total writes: %llu\n", writes);
    logOSS("Total grants: %llu\n", grants);
    if (requests != reads + writes || requests != grants) failed = 1;
    logOSS("OSS: Stage 3 %s\n", (failed || stopRequested) ? "FAILED" : "PASS");
    if (fflush(stdout) == EOF || ferror(stdout)) failed = 1;
    if (ferror(logFile)) failed = 1;
    if (fclose(logFile) == EOF) { perror("fclose"); failed = 1; }
    return (failed || stopRequested) ? 1 : 0;

badOptions:
    fprintf(stderr, "Invalid command-line options\n");
    printHelp(argv[0]);
    return 1;
}
