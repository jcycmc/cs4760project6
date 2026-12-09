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
#define HALF_SECOND_NS 500000000ULL
#define SAFETY_ALARM_SECONDS 15
#define LAUNCH_CUTOFF_NS (5ULL * BILLION)

struct PCB {
    int occupied;
    pid_t pid;
    int simulatedPid;
    unsigned long long startTime;
    unsigned long long lifetime;
    int blocked;
    unsigned long long eventWait;
    int pageTable[PAGE_COUNT];
};

struct FrameTable {
    int occupied, owner, page, dirtyBit;
    unsigned long long lastUsed;
    unsigned long long loadedOrder; /* FIFO insertion order; not updated on hits. */
};

static volatile sig_atomic_t stopRequested = 0;
static FILE *logFile = NULL;
static int verbose = 1;

static void signalHandler(int sig)
{
    stopRequested = sig;
}

/* Assignment 5 dual-output logging, without the resource-log cap. */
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
    printf("Stage 5: paging, immediate page faults and temporary FIFO replacement.\n");
    printf("-t maximum simulated lifetime; -i simulated launch interval.\n-s capped at 18; -q suppresses per-access logs; -v enables them.\n");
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
            frames[f].page != -1 || frames[f].dirtyBit || frames[f].lastUsed || frames[f].loadedOrder)
            return -1;
    return 0;
}

/* Check both directions of the page-table/frame-table mapping. */
static int verifyMemory(const struct PCB table[],
                        const struct FrameTable frames[])
{
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        for (int page = 0; page < PAGE_COUNT; ++page) {
            int f = table[p].pageTable[page];
            if (f == -1) continue;
            if (!table[p].occupied || f < 0 || f >= FRAME_COUNT ||
                !frames[f].occupied || frames[f].owner != p ||
                frames[f].page != page) return -1;
        }
    }
    for (int f = 0; f < FRAME_COUNT; ++f) {
        const struct FrameTable *frame = &frames[f];
        if (!frame->occupied) {
            if (frame->owner != -1 || frame->page != -1 ||
                frame->dirtyBit || frame->lastUsed || frame->loadedOrder)
                return -1;
            continue;
        }
        int p = frame->owner, page = frame->page;
        if (p < 0 || p >= MAX_PROCESSES || page < 0 || page >= PAGE_COUNT ||
            !table[p].occupied || table[p].pageTable[page] != f ||
            !frame->loadedOrder || frame->dirtyBit) return -1;
    }
    return 0;
}

static int chooseFrame(const struct FrameTable frames[])
{
    for (int f = 0; f < FRAME_COUNT; ++f)
        if (!frames[f].occupied) return f;
    int victim = 0;
    for (int f = 1; f < FRAME_COUNT; ++f)
        if (frames[f].loadedOrder < frames[victim].loadedOrder)
            victim = f;
    return victim;
}

static int loadPage(struct PCB table[], struct FrameTable frames[],
                    int slot, int page, unsigned long long order,
                    unsigned long long *replacements)
{
    int f = chooseFrame(frames);
    struct FrameTable *frame = &frames[f];
    if (frame->occupied) {
        int oldOwner = frame->owner, oldPage = frame->page;
        if (verbose) logOSS("OSS: Replacing frame %d (P%d page %d) with P%d page %d\n",
                            f, table[oldOwner].simulatedPid, oldPage,
                            table[slot].simulatedPid, page);
        /* Invalidate the old owner's mapping BEFORE reusing the frame. */
        table[oldOwner].pageTable[oldPage] = -1;
        ++*replacements;
    }
    clearFrame(frame);
    frame->occupied = 1;
    frame->owner = slot;
    frame->page = page;
    frame->loadedOrder = order;
    table[slot].pageTable[page] = f;
    if (verbose) logOSS("OSS: Loaded P%d page %d into frame %d\n",
                        table[slot].simulatedPid, page, f);
    return f;
}

/* Clear BOTH the frame and its page-table entry before PCB reuse. */
static int releaseFrames(struct PCB table[], struct FrameTable frames[],
                         int slot)
{
    int released = 0;
    for (int page = 0; page < PAGE_COUNT; ++page) {
        int f = table[slot].pageTable[page];
        if (f == -1) continue;
        clearFrame(&frames[f]);
        table[slot].pageTable[page] = -1;
        ++released;
    }
    return released;
}

static int countOccupied(const struct FrameTable frames[])
{
    int occupied = 0;
    for (int f = 0; f < FRAME_COUNT; ++f)
        occupied += frames[f].occupied != 0;
    return occupied;
}

/* Print actual mappings every half simulated second, even in quiet mode. */
static void printMemory(const struct PCB table[],
                        const struct FrameTable frames[],
                        const struct Clock *clock)
{
    logOSS("OSS: Memory map at %u:%09u; occupied %d/%d\n",
           clock->seconds, clock->nanoseconds, countOccupied(frames), FRAME_COUNT);
    logOSS("Frame Occupied Process Page Dirty LastUsed(ns) FIFOOrder\n");
    for (int f = 0; f < FRAME_COUNT; ++f) {
        const struct FrameTable *frame = &frames[f];
        logOSS("%5d %8s %7d %4d %5d %12llu %9llu\n", f,
               frame->occupied ? "Yes" : "No",
               frame->occupied ? table[frame->owner].simulatedPid : -1,
               frame->page, frame->dirtyBit, frame->lastUsed, frame->loadedOrder);
    }
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (!table[p].occupied) continue;
        logOSS("P%d page table: [", table[p].simulatedPid);
        for (int page = 0; page < PAGE_COUNT; ++page)
            logOSS(" %d", table[p].pageTable[page]);
        logOSS(" ]\n");
    }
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

static int realElapsedAtLeast(const struct timespec *started,
                              unsigned long long threshold)
{
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) == -1) return -1;
    long long seconds = (long long)now.tv_sec - (long long)started->tv_sec;
    long long nanos = (long long)now.tv_nsec - (long long)started->tv_nsec;
    long long elapsed = seconds * (long long)BILLION + nanos;
    return elapsed >= 0 && (unsigned long long)elapsed >= threshold;
}

static int findFreePCB(const struct PCB table[])
{
    for (int p = 0; p < MAX_PROCESSES; ++p)
        if (!table[p].occupied) return p;
    return -1;
}

/* Search circularly, starting immediately after the last selection. */
static int selectWorker(const struct PCB table[], int *nextSlot)
{
    for (int step = 0; step < MAX_PROCESSES; ++step) {
        int slot = (*nextSlot + step) % MAX_PROCESSES;
        if (table[slot].occupied && !table[slot].blocked) {
            *nextSlot = (slot + 1) % MAX_PROCESSES;
            return slot;
        }
    }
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
        case 'v': verbose = 1; break;
        case 'q': verbose = 0; break;
        default: goto badOptions;
        }
    }
    if (optind != argc) goto badOptions;
    if (maxSimultaneous > MAX_SIMULTANEOUS)
        maxSimultaneous = MAX_SIMULTANEOUS;
    if (maxSimultaneous > totalWorkers)
        maxSimultaneous = totalWorkers;
    struct PCB table[MAX_PROCESSES];
    struct FrameTable frames[FRAME_COUNT];
    for (int p = 0; p < MAX_PROCESSES; ++p) clearPCB(&table[p]);
    for (int f = 0; f < FRAME_COUNT; ++f) clearFrame(&frames[f]);
    struct Clock *clock = (void *)-1;
    int shmid = -1, msgid = -1, failed = 0;
    int launched = 0, completed = 0, running = 0, peakRunning = 0;
    int nextSlot = 0, launchClosed = 0;
    unsigned long long nextLaunch = 0, nextPrint = HALF_SECOND_NS;
    unsigned long long interval = (unsigned long long)(launchInterval * BILLION);
    struct timespec realStart;
    unsigned long long requests = 0, reads = 0, writes = 0, grants = 0;
    unsigned long long hits = 0, faults = 0, replacements = 0, reclaimed = 0;
    int peakFrames = 0;
    unsigned long long maximum = (unsigned long long)(maxWorkerTime * BILLION);
    srand((unsigned int)time(NULL) ^ (unsigned int)getpid());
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
    logOSS("OSS: Assignment 6 Stage 5\n");
    alarm(SAFETY_ALARM_SECONDS);
    if (clock_gettime(CLOCK_MONOTONIC, &realStart) == -1) {
        perror("clock_gettime"); failed = 1; goto cleanup;
    }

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

    while (!stopRequested) {
        int cutoff = realElapsedAtLeast(&realStart, LAUNCH_CUTOFF_NS);
        if (cutoff == -1) {
            perror("clock_gettime"); failed = 1; goto cleanup;
        }
        if (cutoff && !launchClosed && launched < totalWorkers) {
            launchClosed = 1;
            logOSS("OSS: Five-second real-time launch cutoff reached; draining workers\n");
        }
        if (running == 0 && (launchClosed || launched >= totalWorkers)) break;

        unsigned long long now = clockValue(clock);
        if (!launchClosed && launched < totalWorkers &&
            running < maxSimultaneous && now >= nextLaunch) {
            int slot = findFreePCB(table);
            if (slot < 0) { failed = 1; goto cleanup; }
            struct PCB *pcb = &table[slot];
            double fraction = (double)rand() / ((double)RAND_MAX + 1.0);
            unsigned long long lifetime =
                (unsigned long long)(fraction * (long double)maximum);
            char durationText[32];
            snprintf(durationText, sizeof(durationText), "%llu", lifetime);
            if (fflush(NULL) == EOF) { failed = 1; goto cleanup; }
            if (stopRequested) goto cleanup;
            /* Check again immediately before starting another child. */
            cutoff = realElapsedAtLeast(&realStart, LAUNCH_CUTOFF_NS);
            if (cutoff == -1) { perror("clock_gettime"); failed = 1; goto cleanup; }
            if (cutoff) continue;
            pid_t child = fork();
            if (child == -1) { perror("fork"); failed = 1; goto cleanup; }
            if (child == 0) {
                if (shmdt(clock) == -1) { perror("child shmdt"); _exit(1); }
                execl("./user_proc", "./user_proc", durationText, (char *)NULL);
                perror("execl user_proc"); _exit(1);
            }
            clearPCB(pcb);
            pcb->occupied = 1;
            pcb->pid = child;
            pcb->simulatedPid = ++launched;
            pcb->startTime = now;
            pcb->lifetime = lifetime;
            ++running;
            if (running > peakRunning) peakRunning = running;
            nextLaunch = now + interval;
            struct Message ready = {0};
            int childStatus = 0;
            if (receiveReply(msgid, child, &pcb->pid, &childStatus, &ready) == -1) {
                perror("OSS READY"); failed = 1; goto cleanup;
            }
            if (ready.status != READY || ready.observedTime != now || pcb->pid <= 0) {
                logOSS("OSS: Invalid READY response\n"); failed = 1; goto cleanup;
            }
            logOSS("OSS: P%d PID %ld READY; slot %d; lifetime %llu ns; clock %llu ns; active %d\n",
                   pcb->simulatedPid, (long)child, slot, lifetime, now, running);
        }

        int slot = selectWorker(table, &nextSlot);
        if (slot >= 0) {
            struct PCB *pcb = &table[slot];
            pid_t expected = pcb->pid;
            struct Message reply = {0};
            int childStatus = 0;
            if (verbose) logOSS("OSS: Dispatching P%d from slot %d at %u:%09u\n",
                                pcb->simulatedPid, slot, clock->seconds, clock->nanoseconds);
            if (sendMessage(msgid, expected, DISPATCH, -1, 0) == -1 ||
                receiveReply(msgid, expected, &pcb->pid, &childStatus, &reply) == -1) {
                perror("OSS dispatch exchange"); failed = 1; goto cleanup;
            }
            now = clockValue(clock);
            if (reply.observedTime != now) {
                logOSS("OSS: Shared clock mismatch\n"); failed = 1; goto cleanup;
            }
            int expired = now - pcb->startTime >= pcb->lifetime;
            if (expired && reply.status == TERMINATED) {
                if (pcb->pid > 0) {
                    pid_t waited;
                    do { waited = waitpid(pcb->pid, &childStatus, 0); }
                    while (waited == -1 && errno == EINTR && !stopRequested);
                    if (waited != pcb->pid) { perror("waitpid"); failed = 1; goto cleanup; }
                    pcb->pid = -1;
                }
                if (!WIFEXITED(childStatus) || WEXITSTATUS(childStatus) != 0) {
                    logOSS("OSS: Worker exit failure\n"); failed = 1; goto cleanup;
                }
                logOSS("OSS: P%d TERMINATED at %u:%09u; slot %d released; active %d\n",
                       pcb->simulatedPid, clock->seconds, clock->nanoseconds, slot, running - 1);
                if (verifyMemory(table, frames) == -1) {
                    logOSS("OSS: Memory mapping invariant failed before release\n");
                    failed = 1; goto cleanup;
                }
                int released = releaseFrames(table, frames, slot);
                reclaimed += (unsigned long long)released;
                logOSS("OSS: Reclaimed %d frames from P%d\n", released, pcb->simulatedPid);
                clearPCB(pcb);
                --running;
                ++completed;
            } else {
                if (expired || reply.status != REQUEST || pcb->pid <= 0) {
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
                if (verbose) logOSS("OSS: P%d requesting %s of address %d (page %d, offset %d) at %u:%09u\n",
                       pcb->simulatedPid, reply.write ? "write" : "read", reply.address, page, offset,
                       clock->seconds, clock->nanoseconds);
                if (verifyMemory(table, frames) == -1) {
                    logOSS("OSS: Memory mapping invariant failed before access\n");
                    failed = 1; goto cleanup;
                }
                int frame = pcb->pageTable[page];
                if (frame == -1) {
                    ++faults;
                    if (verbose) logOSS("OSS: Page fault for P%d page %d\n",
                                        pcb->simulatedPid, page);
                    frame = loadPage(table, frames, slot, page, faults, &replacements);
                } else {
                    ++hits;
                    if (verbose) logOSS("OSS: Page hit for P%d page %d in frame %d\n",
                                        pcb->simulatedPid, page, frame);
                }

                incrementClock(clock, ACCESS_NS);
                frames[frame].lastUsed = clockValue(clock);
                int occupied = countOccupied(frames);
                if (occupied > peakFrames) peakFrames = occupied;
                if (sendMessage(msgid, expected, GRANTED, reply.address, reply.write) == -1) {
                    perror("OSS GRANTED"); failed = 1; goto cleanup;
                }
                ++grants;
                if (verbose) logOSS("OSS: P%d granted %s of address %d at %u:%09u\n",
                       pcb->simulatedPid, reply.write ? "write" : "read", reply.address,
                       clock->seconds, clock->nanoseconds);
            }
        }
        if (verifyMemory(table, frames) == -1) {
            logOSS("OSS: Memory mapping invariant failed after dispatch\n");
            failed = 1; goto cleanup;
        }
        /* Advance even when there is no runnable worker. */
        incrementClock(clock, TICK_NS);
        if (clockValue(clock) >= nextPrint) {
            printMemory(table, frames, clock);
            nextPrint = (clockValue(clock) / HALF_SECOND_NS + 1) * HALF_SECOND_NS;
        }
    }
    if (!stopRequested) {
        if (verifyEmptyMemory(table, frames) == -1 || running != 0 || launched != completed)
            failed = 1;
        for (int p = 0; p < MAX_PROCESSES; ++p)
            if (table[p].occupied) failed = 1;
        if (!failed) logOSS("OSS: All PCBs cleared; all %d frames are free\n", FRAME_COUNT);
    }

cleanup:
    /* Remove queue, terminate/reap any remaining children, then remove clock. */
    if (msgid != -1) {
        if (msgctl(msgid, IPC_RMID, NULL) == -1) {
            perror("msgctl IPC_RMID"); failed = 1;
        } else logOSS("OSS: Message queue ID %d removed\n", msgid);
    }
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        pid_t child = table[p].pid;
        if (!table[p].occupied || child <= 0) continue;
        if (kill(child, SIGKILL) == -1 && errno != ESRCH) {
            perror("kill"); failed = 1;
        }
    }
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        pid_t child = table[p].pid;
        if (!table[p].occupied || child <= 0) continue;
        pid_t waited;
        do { waited = waitpid(child, NULL, 0); } while (waited == -1 && errno == EINTR);
        if (waited == -1 && errno != ECHILD) { perror("waitpid cleanup"); failed = 1; }
        clearPCB(&table[p]);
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
    logOSS("Peak simultaneous workers: %d\n", peakRunning);
    logOSS("Total memory requests: %llu\n", requests);
    logOSS("Total reads: %llu\n", reads);
    logOSS("Total writes: %llu\n", writes);
    logOSS("Total grants: %llu\n", grants);
    logOSS("Total page hits: %llu\n", hits);
    logOSS("Total page faults: %llu\n", faults);
    logOSS("Total frame replacements: %llu\n", replacements);
    logOSS("Frames reclaimed on normal termination: %llu\n", reclaimed);
    logOSS("Peak occupied frames: %d\n", peakFrames);
    logOSS("Page fault percentage: %.2f%%\n",
           requests ? 100.0 * (double)faults / (double)requests : 0.0);
    if (requests != reads + writes || requests != grants ||
        requests != hits + faults || replacements > faults) failed = 1;
    /* Every loaded page is eventually evicted or reclaimed at normal exit. */
    if (!stopRequested && !failed && faults != replacements + reclaimed) failed = 1;
    logOSS("OSS: Stage 5 %s\n", (failed || stopRequested) ? "FAILED" : "PASS");
    if (fflush(stdout) == EOF || ferror(stdout)) failed = 1;
    if (ferror(logFile)) failed = 1;
    if (fclose(logFile) == EOF) { perror("fclose"); failed = 1; }
    return (failed || stopRequested) ? 1 : 0;

badOptions:
    fprintf(stderr, "Invalid command-line options\n");
    printHelp(argv[0]);
    return 1;
}
