#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <math.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/msg.h>
#include <sys/shm.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "ipc.h"

#define TICK_NS 10000000ULL
#define HALF_SECOND_NS 500000000ULL
#define DEADLOCK_INTERVAL_NS BILLION
#define LAUNCH_CUTOFF_NS (5ULL * BILLION) /* Stage 8: five REAL seconds, measured using CLOCK_MONOTONIC. */
#define SAFETY_ALARM_SECONDS 15
#define MAX_LOG_LINES 10000U

struct ResourceDescriptor { int total, available; };
struct PCB {
    int occupied;
    pid_t pid;
    int simulatedPid;
    unsigned long long startTime;
    int blocked;
    int resourcesAllocated[RESOURCE_CLASSES];
    int requestedResource;
    unsigned long long requestOrder; /* FIFO order for blocked requests */
};

static volatile sig_atomic_t stopRequested = 0;
static FILE *logFile = NULL;
static unsigned int logLines = 0;
static int verbose = 1;
static unsigned long long grantsSinceStart = 0;

static void signalHandler(int sig) { stopRequested = sig; }

/* Stage 8 logging: ordinary output is capped at 10000 complete lines.
 * Unlike Stage 5, this implementation does not cut a log line in half.
 * Final statistics
 * bypass this cap, as explicitly required by Assignment 5. */
static void outputOSS(int force, const char *fmt, va_list args)
{
    if (!force && logLines >= MAX_LOG_LINES) return;
    va_list copy;
    va_copy(copy, args);
    int needed = vsnprintf(NULL, 0, fmt, copy);
    va_end(copy);
    if (needed < 0) return;
    char *buffer = malloc((size_t)needed + 1);
    if (!buffer) return;
    vsnprintf(buffer, (size_t)needed + 1, fmt, args);
    /* A line is counted only once it is complete; don't truncate lines. */
    char *line = buffer;
    while (*line) {
        char *end = strchr(line, '\n');
        size_t length = end ? (size_t)(end - line + 1) : strlen(line);
        if (force || logLines < MAX_LOG_LINES) {
            fwrite(line, 1, length, stdout);
            if (logFile) fwrite(line, 1, length, logFile);
            if (!force && end) ++logLines;
        }
        line += length;
    }
    free(buffer);
    fflush(stdout);
    if (logFile) fflush(logFile);
}
static void logOSS(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    outputOSS(0, fmt, args);
    va_end(args);
}
static void finalOSS(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    outputOSS(1, fmt, args);
    va_end(args);
}
static int realElapsedAtLeast(const struct timespec *started,
                              unsigned long long threshold)
{
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) == -1) return 1;
    long long seconds = (long long)now.tv_sec - (long long)started->tv_sec;
    long long nanos = (long long)now.tv_nsec - (long long)started->tv_nsec;
    long long elapsed = seconds * (long long)BILLION + nanos;
    return elapsed >= 0 && (unsigned long long)elapsed >= threshold;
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
    printf("Stage 8: resource management, deadlock recovery, and final reporting.\n");
    printf("-v verbose resource-event logs (default); -q quiet event logs.\n");
}
static int sendMessage(int q, pid_t pid, int status, int resource)
{
    struct Message m = { .mtype = (long)pid, .sender = getpid(),
                         .status = status, .resource = resource };
    while (!stopRequested) {
        if (msgsnd(q, &m, MESSAGE_SIZE, 0) == 0) return 0;
        if (errno != EINTR) return -1;
    }
    errno = EINTR;
    return -1;
}
static int receiveReply(int q, pid_t pid, struct Message *m)
{
    while (!stopRequested) {
        ssize_t n = msgrcv(q, m, MESSAGE_SIZE, (long)getpid(), 0);
        if (n == -1 && errno == EINTR) continue;
        if (n != (ssize_t)MESSAGE_SIZE || m->sender != pid) {
            if (n >= 0) errno = EPROTO;
            return -1;
        }
        return 0;
    }
    errno = EINTR;
    return -1;
}
static int findFreePCB(const struct PCB table[])
{
    for (int i = 0; i < MAX_PROCESSES; ++i)
        if (!table[i].occupied) return i;
    return -1;
}
static int verifyResources(const struct PCB table[],
                           const struct ResourceDescriptor res[])
{
    for (int r = 0; r < RESOURCE_CLASSES; ++r) {
        int allocated = 0;
        for (int p = 0; p < MAX_PROCESSES; ++p) {
            if (!table[p].occupied) continue;
            int owned = table[p].resourcesAllocated[r];
            if (owned < 0 || owned > INSTANCES_PER_RESOURCE) return -1;
            allocated += owned;
        }
        if (res[r].total != INSTANCES_PER_RESOURCE ||
            res[r].available < 0 || res[r].available > res[r].total ||
            allocated + res[r].available != res[r].total) return -1;
    }
    return 0;
}
static void printTables(const struct PCB table[],
                        const struct ResourceDescriptor res[],
                        const struct Clock *clock)
{
    logOSS("OSS PID:%ld SysClockS:%u SysClockNano:%09u\n",
           (long)getpid(), clock->seconds, clock->nanoseconds);
    logOSS("Slot Occupied SimPID ActualPID Blocked Request\n");
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (!table[p].occupied) continue;
        logOSS("%4d %8d %6d %9ld %7d %7d\n", p,
               table[p].occupied, table[p].simulatedPid,
               (long)table[p].pid, table[p].blocked,
               table[p].requestedResource);
    }
    logOSS("Current system resources\n");
    logOSS("           R0  R1  R2  R3  R4\n");
    logOSS("Total    ");
    for (int r = 0; r < RESOURCE_CLASSES; ++r) logOSS("%4d", res[r].total);
    logOSS("\nAvailable");
    for (int r = 0; r < RESOURCE_CLASSES; ++r) logOSS("%4d", res[r].available);
    logOSS("\nResources allocated:\n");
    logOSS("           R0  R1  R2  R3  R4\n");
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (!table[p].occupied) continue;
        logOSS("P%-9d", table[p].simulatedPid);
        for (int r = 0; r < RESOURCE_CLASSES; ++r)
            logOSS("%4d", table[p].resourcesAllocated[r]);
        logOSS("\n");
    }
    logOSS("Processes blocked on resources:\n");
    int count = 0;
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (table[p].occupied && table[p].blocked) {
            logOSS("P%d waiting on R%d\n", table[p].simulatedPid,
                   table[p].requestedResource);
            ++count;
        }
    }
    if (!count) logOSS("None\n");
}
/* A blocked request is kept in the PCB rather than in a second array.
 * requestOrder gives a FIFO waiting order within each resource class.
 * When an instance is free, wake the oldest waiting requester of that class.
 * The worker remains asleep in msgrcv until GRANTED is sent.
 */
static int grantWaiting(struct PCB table[],
                        struct ResourceDescriptor res[], int msgid,
                        const struct Clock *clock,
                        unsigned long long *deferredGrants)
{
    for (int r = 0; r < RESOURCE_CLASSES; ++r) {
        while (res[r].available > 0) {
            int chosen = -1;
            for (int p = 0; p < MAX_PROCESSES; ++p) {
                if (!table[p].occupied || !table[p].blocked ||
                    table[p].requestedResource != r) continue;
                if (chosen == -1 ||
                    table[p].requestOrder < table[chosen].requestOrder)
                    chosen = p;
            }
            if (chosen == -1) break;
            struct PCB *pcb = &table[chosen];
            --res[r].available;
            ++pcb->resourcesAllocated[r];
            pcb->blocked = 0;
            pcb->requestedResource = -1;
            pcb->requestOrder = 0;
            ++*deferredGrants;
            ++grantsSinceStart;
            if (grantsSinceStart % 20 == 0)
                printTables(table, res, clock);
            if (verbose) logOSS("OSS: Unblocking P%d, granting queued R%d at %u:%09u\n",
                   pcb->simulatedPid, r, clock->seconds, clock->nanoseconds);
            if (sendMessage(msgid, pcb->pid, GRANTED, r) == -1)
                return -1;
        }
    }
    return 0;
}

/* Stage 6: deadlock detection for multiple instances of each resource class.
 * Work starts with available instances. A runnable process has no pending
 * request and may finish, releasing its allocation. A blocked process needs
 * exactly one instance of its requested resource to proceed. Repeat until
 * no further process can finish. Remaining processes are deadlocked.
 * This function DOES NOT terminate or change any actual process or resource.
 * It writes a deadlocked-slot mask for the recovery caller.
 */
static int detectDeadlock(const struct PCB table[],
                          const struct ResourceDescriptor res[],
                          const struct Clock *clock, int deadlocked[MAX_PROCESSES])
{
    int work[RESOURCE_CLASSES];
    int finish[MAX_PROCESSES];
    for (int r = 0; r < RESOURCE_CLASSES; ++r)
        work[r] = res[r].available;
    for (int p = 0; p < MAX_PROCESSES; ++p)
        finish[p] = !table[p].occupied;

    int progress;
    do {
        progress = 0;
        for (int p = 0; p < MAX_PROCESSES; ++p) {
            if (finish[p]) continue;
            int requested = table[p].requestedResource;
            if (table[p].blocked &&
                (requested < 0 || requested >= RESOURCE_CLASSES ||
                 work[requested] < 1))
                continue;
            for (int r = 0; r < RESOURCE_CLASSES; ++r)
                work[r] += table[p].resourcesAllocated[r];
            finish[p] = 1;
            progress = 1;
        }
    } while (progress);

    int count = 0;
    for (int p = 0; p < MAX_PROCESSES; ++p)
        deadlocked[p] = table[p].occupied && !finish[p];
    logOSS("OSS running deadlock detection at %u:%09u\n",
           clock->seconds, clock->nanoseconds);
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (deadlocked[p]) {
            logOSS("OSS: Deadlocked P%d waiting for R%d\n",
                   table[p].simulatedPid, table[p].requestedResource);
            ++count;
        }
    }
    if (!count) logOSS("OSS: No deadlock detected.\n");
    else logOSS("OSS: %d deadlocked process(es) detected; "
                "selecting one victim.\n", count);
    return count;
}

/* Stage 7: pick one deadlocked victim: highest total allocation, then lowest
 * simulated PID for deterministic tie-breaking. Reclaiming more instances
 * increases the chance that queued requests can proceed. */
static int chooseDeadlockVictim(const struct PCB table[],
                                const int deadlocked[MAX_PROCESSES])
{
    int victim = -1, mostHeld = -1;
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (!deadlocked[p]) continue;
        int held = 0;
        for (int r = 0; r < RESOURCE_CLASSES; ++r)
            held += table[p].resourcesAllocated[r];
        if (victim < 0 || held > mostHeld ||
            (held == mostHeld &&
             table[p].simulatedPid < table[victim].simulatedPid)) {
            victim = p;
            mostHeld = held;
        }
    }
    return victim;
}

/* Stage 7: the victim is blocked in msgrcv, so it cannot exit normally.
 * Terminate and REAP it before making its resources available again.
 * The message queue remains intact for all surviving workers. */
static int terminateDeadlockVictim(struct PCB *pcb)
{
    pid_t pid = pcb->pid;
    if (kill(pid, SIGKILL) == -1 && errno != ESRCH)
        return -1;
    int status = 0;
    pid_t waited;
    do { waited = waitpid(pid, &status, 0); }
    while (waited == -1 && errno == EINTR && !stopRequested);
    if (waited != pid) return -1;
    return 0;
}

static void releaseAll(struct PCB *pcb, struct ResourceDescriptor res[])
{
    for (int r = 0; r < RESOURCE_CLASSES; ++r) {
        int owned = pcb->resourcesAllocated[r];
        if (owned) {
            res[r].available += owned;
            logOSS("OSS: Reclaimed %d of R%d from P%d\n",
                   owned, r, pcb->simulatedPid);
            pcb->resourcesAllocated[r] = 0;
        }
    }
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
        case 'v': verbose = 1; break;
        case 'q': verbose = 0; break;
        default: goto badOptions;
        }
    }
    if (optind != argc) goto badOptions;
    if (maxSimultaneous > MAX_PROCESSES) maxSimultaneous = MAX_PROCESSES;
    if (maxSimultaneous > totalWorkers) maxSimultaneous = totalWorkers;

    logFile = fopen(filename, "w");
    if (!logFile) { perror("fopen"); return 1; }
    struct PCB table[MAX_PROCESSES] = {0};
    struct ResourceDescriptor res[RESOURCE_CLASSES];
    for (int r = 0; r < RESOURCE_CLASSES; ++r) {
        res[r].total = INSTANCES_PER_RESOURCE;
        res[r].available = INSTANCES_PER_RESOURCE;
    }
    for (int p = 0; p < MAX_PROCESSES; ++p) table[p].requestedResource = -1;
    struct Clock *clock = (void *)-1;
    int shmid = -1, msgid = -1, failed = 0;
    int launched = 0, running = 0, completed = 0;
    unsigned long long nextLaunch = 0, nextPrint = HALF_SECOND_NS;
    unsigned long long nextDeadlock = DEADLOCK_INTERVAL_NS;
    unsigned long long deadlockChecks = 0, detectionsWithDeadlock = 0;
    unsigned long long deadlockVictims = 0;
    unsigned long long interval = (unsigned long long)(launchInterval * BILLION);
    unsigned long long requests = 0, immediateGrants = 0, releases = 0;
    unsigned long long blockedRequests = 0, deferredGrants = 0;
    unsigned long long requestSequence = 0;
    unsigned long long maximum = (unsigned long long)(maxWorkerTime * BILLION);
    srand((unsigned int)time(NULL) ^ (unsigned int)getpid());

    struct sigaction sa = {0};
    sa.sa_handler = signalHandler;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGINT, &sa, NULL) == -1 ||
        sigaction(SIGTERM, &sa, NULL) == -1 ||
        sigaction(SIGALRM, &sa, NULL) == -1) {
        perror("sigaction"); failed = 1; goto cleanup;
    }
    alarm(SAFETY_ALARM_SECONDS); /* Safety only; launch cutoff is 5 REAL seconds. */
    struct timespec realStart;
    if (clock_gettime(CLOCK_MONOTONIC, &realStart) == -1) {
        perror("clock_gettime"); failed = 1; goto cleanup;
    }
    shmid = shmget(IPC_PRIVATE, sizeof(struct Clock), IPC_CREAT | 0600);
    if (shmid == -1) { perror("shmget"); failed = 1; goto cleanup; }
    clock = shmat(shmid, NULL, 0);
    if (clock == (void *)-1) { perror("shmat"); failed = 1; goto cleanup; }
    *clock = (struct Clock){0};
    msgid = msgget(IPC_PRIVATE, IPC_CREAT | 0600);
    if (msgid == -1) { perror("msgget"); failed = 1; goto cleanup; }
    char id[32];
    snprintf(id, sizeof(id), "%d", shmid);
    if (setenv(SHM_ENV, id, 1) == -1) { failed = 1; goto cleanup; }
    snprintf(id, sizeof(id), "%d", msgid);
    if (setenv(MSG_ENV, id, 1) == -1) { failed = 1; goto cleanup; }
    logOSS("OSS starting PID:%ld -n %d -s %d -t %.3f -i %.3f\n",
           (long)getpid(), totalWorkers, maxSimultaneous,
           maxWorkerTime, launchInterval);
    printTables(table, res, clock);

    /* Retained from Stage 5: round-robin selection of runnable workers only.
     * Stage 8 also uses a real-time cutoff for new worker launches. */
    int nextSlot = 0;
    while (!stopRequested && (running > 0 ||
           (launched < totalWorkers &&
            !realElapsedAtLeast(&realStart, LAUNCH_CUTOFF_NS)))) {
        unsigned long long now = clockValue(clock);
        if (launched < totalWorkers && running < maxSimultaneous &&
            now >= nextLaunch &&
            !realElapsedAtLeast(&realStart, LAUNCH_CUTOFF_NS)) {
            int slot = findFreePCB(table);
            if (slot < 0) { failed = 1; break; }
            /* A random maximum lifetime, measured in simulated nanoseconds. */
            double fraction = (double)rand() / ((double)RAND_MAX + 1.0);
            unsigned long long duration =
                (unsigned long long)(fraction * (long double)maximum);
            char durationText[32];
            snprintf(durationText, sizeof(durationText), "%llu", duration);
            fflush(NULL);
            pid_t pid = fork();
            if (pid == -1) { perror("fork"); failed = 1; break; }
            if (pid == 0) {
                shmdt(clock);
                execl("./user_proc", "./user_proc", durationText, (char *)NULL);
                perror("execl user_proc");
                _exit(1);
            }
            table[slot] = (struct PCB){ .occupied = 1, .pid = pid,
                .simulatedPid = launched + 1, .startTime = now,
                .requestedResource = -1 };
            ++launched;
            ++running;
            nextLaunch = now + interval;
            struct Message ready = {0};
            if (receiveReply(msgid, pid, &ready) == -1 ||
                ready.status != READY) {
                if (!stopRequested) { perror("OSS READY"); failed = 1; }
                break;
            }
            logOSS("OSS: P%d PID %ld ready; lifetime %llu ns\n",
                   table[slot].simulatedPid, (long)pid, duration);
        }
        /* Stage 8: advance simulated clock by 10 ms before dispatch. */
        incrementClock(clock, TICK_NS);
        /* Attempt FIFO unblocking before selecting a runnable worker. */
        if (grantWaiting(table, res, msgid, clock, &deferredGrants) == -1) {
            if (!stopRequested) { perror("OSS granting queued request"); failed = 1; }
            break;
        }
        /* Find the next live, unblocked worker. */
        int slot = -1;
        for (int step = 0; step < MAX_PROCESSES; ++step) {
            int candidate = (nextSlot + step) % MAX_PROCESSES;
            if (table[candidate].occupied && !table[candidate].blocked) {
                slot = candidate;
                nextSlot = (candidate + 1) % MAX_PROCESSES;
                break;
            }
        }
        if (slot >= 0) {
            struct PCB *pcb = &table[slot];
            pid_t pid = pcb->pid;
            struct Message reply = {0};
            if (sendMessage(msgid, pid, DISPATCH, -1) == -1 ||
                receiveReply(msgid, pid, &reply) == -1) {
                if (!stopRequested) { perror("OSS worker exchange"); failed = 1; }
                break;
            }
            if (reply.status == TERMINATED) {
                releaseAll(pcb, res);
                if (grantWaiting(table, res, msgid, clock,
                                 &deferredGrants) == -1) {
                    if (!stopRequested) { perror("OSS wake after termination"); failed = 1; }
                    break;
                }
                int status = 0;
                pid_t waited;
                do { waited = waitpid(pid, &status, 0); }
                while (waited == -1 && errno == EINTR && !stopRequested);
                if (waited != pid || !WIFEXITED(status) || WEXITSTATUS(status)) {
                    if (!stopRequested) { perror("OSS waitpid/worker"); failed = 1; }
                    break;
                }
                logOSS("OSS: P%d terminated normally at %u:%09u\n",
                       pcb->simulatedPid, clock->seconds, clock->nanoseconds);
                *pcb = (struct PCB){ .requestedResource = -1 };
                --running;
                ++completed;
            } else if (reply.status == REQUEST || reply.status == RELEASE) {
                int r = reply.resource;
                if (r < 0 || r >= RESOURCE_CLASSES) {
                    logOSS("OSS: Invalid resource identifier\n");
                    failed = 1; break;
                }
                if (reply.status == REQUEST) {
                    ++requests;
                    if (verbose) logOSS("OSS has detected P%d requesting R%d at %u:%09u\n",
                           pcb->simulatedPid, r,
                           clock->seconds, clock->nanoseconds);
                    if (pcb->resourcesAllocated[r] >= INSTANCES_PER_RESOURCE) {
                        logOSS("OSS: Worker exceeded per-resource maximum\n");
                        failed = 1; break;
                    }
                    if (res[r].available == 0) {
                        /* Do not reply. The worker waits for GRANTED. */
                        pcb->blocked = 1;
                        pcb->requestedResource = r;
                        pcb->requestOrder = ++requestSequence;
                        ++blockedRequests;
                        if (verbose) logOSS("OSS: Blocking P%d waiting for R%d at %u:%09u\n",
                               pcb->simulatedPid, r,
                               clock->seconds, clock->nanoseconds);
                    } else {
                        --res[r].available;
                        ++pcb->resourcesAllocated[r];
                        ++immediateGrants;
                        ++grantsSinceStart;
                        if (grantsSinceStart % 20 == 0)
                            printTables(table, res, clock);
                        if (verbose) logOSS("OSS granting P%d request R%d at %u:%09u\n",
                               pcb->simulatedPid, r,
                               clock->seconds, clock->nanoseconds);
                        if (sendMessage(msgid, pid, GRANTED, r) == -1) {
                            if (!stopRequested) { perror("OSS GRANTED"); failed = 1; }
                            break;
                        }
                    }
                } else {
                    if (pcb->resourcesAllocated[r] <= 0) {
                        logOSS("OSS: Invalid release by P%d of R%d\n",
                               pcb->simulatedPid, r);
                        failed = 1; break;
                    }
                    --pcb->resourcesAllocated[r];
                    ++res[r].available;
                    ++releases;
                    if (verbose) logOSS("OSS acknowledged P%d releasing R%d at %u:%09u\n",
                           pcb->simulatedPid, r,
                           clock->seconds, clock->nanoseconds);
                    if (sendMessage(msgid, pid, RELEASE, r) == -1) {
                        if (!stopRequested) { perror("OSS RELEASE"); failed = 1; }
                        break;
                    }
                    if (grantWaiting(table, res, msgid, clock,
                                     &deferredGrants) == -1) {
                        if (!stopRequested) { perror("OSS wake after release"); failed = 1; }
                        break;
                    }
                }
            } else {
                logOSS("OSS: Unexpected worker status %d\n", reply.status);
                failed = 1; break;
            }
            if (verifyResources(table, res) == -1) {
                logOSS("OSS: Resource accounting invariant failed\n");
                failed = 1; break;
            }
        }
        /* Stage 8: advance simulated clock another 10 ms after dispatch,
         * including when all workers are blocked. */
        incrementClock(clock, TICK_NS);
        /* Stage 6: check at every simulated one-second boundary, including idle
         * periods when all workers are blocked. Never modify allocations. */
        while (clockValue(clock) >= nextDeadlock) {
            ++deadlockChecks;
            int deadlocked[MAX_PROCESSES] = {0};
            int count = detectDeadlock(table, res, clock, deadlocked);
            if (count > 0) {
                ++detectionsWithDeadlock;
                int victim = chooseDeadlockVictim(table, deadlocked);
                if (victim < 0) {
                    logOSS("OSS: Deadlock victim selection failed\n");
                    failed = 1;
                    break;
                }
                struct PCB *pcb = &table[victim];
                logOSS("OSS: Killing deadlocked P%d PID %ld at %u:%09u\n",
                       pcb->simulatedPid, (long)pcb->pid,
                       clock->seconds, clock->nanoseconds);
                if (terminateDeadlockVictim(pcb) == -1) {
                    if (!stopRequested) {
                        perror("OSS waitpid deadlock victim");
                        failed = 1;
                    }
                    break;
                }
                /* Stage 7: no future reply will be sent to this dead process.
                 * Clear the pending request before reusing the PCB slot. */
                pcb->blocked = 0;
                pcb->requestedResource = -1;
                pcb->requestOrder = 0;
                releaseAll(pcb, res);
                *pcb = (struct PCB){ .requestedResource = -1 };
                --running;
                ++deadlockVictims;
                if (grantWaiting(table, res, msgid, clock,
                                 &deferredGrants) == -1) {
                    if (!stopRequested) {
                        perror("OSS wake after deadlock recovery");
                        failed = 1;
                    }
                    break;
                }
                if (verifyResources(table, res) == -1) {
                    logOSS("OSS: Resource accounting invariant failed "
                           "after deadlock recovery\n");
                    failed = 1;
                    break;
                }
                logOSS("OSS: Deadlock recovery complete; %d active "
                       "worker(s) remain\n", running);
            }
            nextDeadlock += DEADLOCK_INTERVAL_NS;
        }
        if (failed || stopRequested) break;
        if (clockValue(clock) >= nextPrint) {
            printTables(table, res, clock);
            nextPrint = (clockValue(clock) / HALF_SECOND_NS + 1)
                        * HALF_SECOND_NS;
        }
    }

cleanup:
    if (stopRequested) logOSS("OSS: Shutdown requested by signal %d\n", stopRequested);
    if (failed) logOSS("OSS: Stopping after an error\n");
    if (msgid != -1 && msgctl(msgid, IPC_RMID, NULL) == -1) {
        perror("msgctl IPC_RMID"); failed = 1;
    }
    for (int p = 0; p < MAX_PROCESSES; ++p)
        if (table[p].occupied) kill(table[p].pid, SIGKILL);
    while (waitpid(-1, NULL, 0) > 0 || errno == EINTR) {
        errno = 0;
    }
    alarm(0);
    if (clock != (void *)-1 && shmdt(clock) == -1) {
        perror("shmdt"); failed = 1;
    }
    if (shmid != -1 && shmctl(shmid, IPC_RMID, NULL) == -1) {
        perror("shmctl IPC_RMID"); failed = 1;
    }
    finalOSS("OSS PID:%ld Terminating\n", (long)getpid());
    finalOSS("Workers launched: %d\n", launched);
    finalOSS("Workers completed normally: %d\n", completed);
    finalOSS("Total resource requests: %llu\n", requests);
    finalOSS("Immediately granted: %llu\n", immediateGrants);
    finalOSS("Total resource releases: %llu\n", releases);
    finalOSS("Requests blocked initially: %llu\n", blockedRequests);
    finalOSS("Deferred requests eventually granted: %llu\n", deferredGrants);
    finalOSS("Immediate grant percentage: %.2f%%\n",
           requests ? 100.0 * (double)immediateGrants / (double)requests : 0.0);
    finalOSS("Deadlock checks: %llu\n", deadlockChecks);
    finalOSS("Checks reporting deadlock: %llu\n", detectionsWithDeadlock);
    finalOSS("Deadlock victims: %llu\n", deadlockVictims);
    finalOSS("Ordinary log lines: %u (maximum %u)\n", logLines, MAX_LOG_LINES);
    if (logFile) fclose(logFile);
    return (failed || stopRequested) ? 1 : 0;
badOptions:
    fprintf(stderr, "Invalid command-line options\n");
    printHelp(argv[0]);
    return 1;
}

