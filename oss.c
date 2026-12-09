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
#define DISK_NS 14000000ULL
#define HALF_SECOND_NS 500000000ULL
#define REPLY_TIMEOUT_NS (15ULL * BILLION)
#define LAUNCH_CUTOFF_NS (5ULL * BILLION)

struct PCB {
    int occupied;
    pid_t pid;
    int simulatedPid;
    unsigned long long startTime;
    unsigned long long lifetime;
    int blocked;
    unsigned long long eventWait; /* valid only for the head of the disk queue */
    int requestedAddress, requestedWrite;
    unsigned long long requestTime;
    unsigned long long accesses, accessTime;
    int pageTable[PAGE_COUNT];
};

struct FrameTable {
    int occupied, owner, page, dirtyBit;
    unsigned long long lastUsed;
    unsigned long long loadedOrder; /* Load order breaks a last-used timestamp tie. */
};

/* One disk device. Only the head request is in service. Its reserved
 * frame is invalidated at service start and mapped at completion. */
struct DiskQueue {
    int slots[MAX_PROCESSES];
    int count, frame, peak;
    unsigned long long completed, allBlocked;
    unsigned long long accessTime; /* latency summed across successful grants */
    unsigned long long dirtyEvictions, diskWrites, dirtySets, dirtyClears;
    int writeback; /* pending dirty writeback for the head request */
};

static volatile sig_atomic_t stopRequested = 0;
static FILE *logFile = NULL;
static int verbose = 1;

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
    printf("Stage 9: LRU paging, FIFO disk I/O and final statistics.\n");
    printf("-t maximum simulated lifetime; -i simulated launch interval.\n-s capped at 18; -q suppresses per-access logs; -v enables them.\n");
}

/* Initialize invalid page mappings and unowned physical frames. */
static void clearPCB(struct PCB *pcb)
{
    *pcb = (struct PCB){ .requestedAddress = -1 };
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
            !frame->loadedOrder || (frame->dirtyBit != 0 && frame->dirtyBit != 1)) return -1;
    }
    return 0;
}

/* Use a free frame first. If full, evict the least recently accessed
 * page. Break equal timestamps by load order (then frame index). */
static int chooseFrame(const struct FrameTable frames[])
{
    for (int f = 0; f < FRAME_COUNT; ++f)
        if (!frames[f].occupied) return f;
    int victim = 0;
    for (int f = 1; f < FRAME_COUNT; ++f)
        if (frames[f].lastUsed < frames[victim].lastUsed ||
            (frames[f].lastUsed == frames[victim].lastUsed &&
             frames[f].loadedOrder < frames[victim].loadedOrder))
            victim = f;
    return victim;
}

/* Reserve a free frame or invalidate the old page before I/O starts.
 * No mapping for the incoming page is visible until its disk read completes. */
static int reserveFrame(struct PCB table[], struct FrameTable frames[],
                        int slot, int page, unsigned long long *replacements,
                        struct DiskQueue *disk)
{
    int f = chooseFrame(frames);
    disk->writeback = 0;
    struct FrameTable *frame = &frames[f];
    if (frame->occupied) {
        int oldOwner = frame->owner, oldPage = frame->page;
        if (verbose) logOSS("OSS: Replacing frame %d (P%d page %d) with P%d page %d; LRU last used %llu ns\n",
                            f, table[oldOwner].simulatedPid, oldPage,
                            table[slot].simulatedPid, page, frame->lastUsed);
        if (frame->dirtyBit) {
            disk->writeback = 1;
            ++disk->dirtyEvictions;
            ++disk->dirtyClears;
            logOSS("OSS: Dirty bit of frame %d set; adding 14 ms disk writeback for P%d page %d\n",
                   f, table[oldOwner].simulatedPid, oldPage);
        }
        table[oldOwner].pageTable[oldPage] = -1;
        ++*replacements;
    }
    clearFrame(frame);
    return f;
}

static void loadPage(struct PCB table[], struct FrameTable frames[],
                     int slot, int page, int f, unsigned long long order)
{
    struct FrameTable *frame = &frames[f];
    frame->occupied = 1;
    frame->owner = slot;
    frame->page = page;
    frame->loadedOrder = order;
    table[slot].pageTable[page] = f;
    if (verbose) logOSS("OSS: Loaded P%d page %d into frame %d\n",
                        table[slot].simulatedPid, page, f);
}

/* Clear BOTH the frame and its page-table entry before PCB reuse. */
static int releaseFrames(struct PCB table[], struct FrameTable frames[],
                         int slot, struct DiskQueue *disk)
{
    int released = 0;
    for (int page = 0; page < PAGE_COUNT; ++page) {
        int f = table[slot].pageTable[page];
        if (f == -1) continue;
        /* Terminated processes discard their private address space. */
        if (frames[f].dirtyBit) ++disk->dirtyClears;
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
                        const struct DiskQueue *disk,
                        const struct Clock *clock)
{
    logOSS("OSS: Memory map at %u:%09u; occupied %d/%d\n",
           clock->seconds, clock->nanoseconds, countOccupied(frames), FRAME_COUNT);
    logOSS("Slot Occupied Process ActualPID Start(ns) Blocked EventWait(ns)\n");
    for (int p = 0; p < MAX_PROCESSES; ++p)
        if (table[p].occupied)
            logOSS("%4d %8d %7d %9ld %12llu %7d %13llu\n", p,
                   table[p].occupied, table[p].simulatedPid, (long)table[p].pid,
                   table[p].startTime, table[p].blocked, table[p].eventWait);
    logOSS("Blocked processes (FIFO disk order):");
    if (!disk->count) logOSS(" none");
    for (int i = 0; i < disk->count; ++i) {
        const struct PCB *p = &table[disk->slots[i]];
        logOSS(" P%d(%s,page=%d)", p->simulatedPid,
               i == 0 ? "in service" : "waiting", p->requestedAddress / PAGE_SIZE);
    }
    logOSS("\n");
    if (disk->count) logOSS("OSS: Frame %d reserved for disk I/O\n", disk->frame);
    logOSS("Frame State    Process Page Dirty LRUs LRUn      LoadOrder\n");
    for (int f = 0; f < FRAME_COUNT; ++f) {
        const struct FrameTable *frame = &frames[f];
        logOSS("%5d %-8s %7d %4d %5d %4llu %09llu %9llu\n", f,
               frame->occupied ? "Occupied" : (disk->count && disk->frame == f ? "Reserved" : "Free"),
               frame->occupied ? table[frame->owner].simulatedPid : -1,
               frame->page, frame->dirtyBit, frame->lastUsed / BILLION,
               frame->lastUsed % BILLION, frame->loadedOrder);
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

/* Record completion only when the access is granted. A page fault includes
 * its FIFO queue waiting time, disk service time and the final 100 ns. */
static int grantAccess(struct PCB *pcb, struct FrameTable *frame,
                       struct Clock *clock, int msgid, int address, int write,
                       unsigned long long requestedAt, unsigned long long *grants,
                       struct DiskQueue *disk)
{
    /* A newly loaded page starts clean; the pending write can dirty it. */
    if (write && !frame->dirtyBit) {
        frame->dirtyBit = 1;
        ++disk->dirtySets;
        if (verbose) logOSS("OSS: Dirty bit set for P%d page %d\n",
                            pcb->simulatedPid, frame->page);
    }
    incrementClock(clock, ACCESS_NS);
    frame->lastUsed = clockValue(clock);
    if (sendMessage(msgid, pcb->pid, GRANTED, address, write) == -1)
        return -1;
    ++*grants;
    ++pcb->accesses;
    unsigned long long latency = clockValue(clock) - requestedAt;
    pcb->accessTime += latency;
    disk->accessTime += latency;
    if (verbose) logOSS("OSS: P%d granted %s of address %d at %u:%09u\n",
                        pcb->simulatedPid, write ? "write" : "read", address,
                        clock->seconds, clock->nanoseconds);
    return 0;
}

/* The next request starts only when it reaches the head of the queue. */
static void startDisk(struct PCB table[], struct FrameTable frames[],
                      struct DiskQueue *disk, const struct Clock *clock,
                      unsigned long long *replacements)
{
    struct PCB *pcb = &table[disk->slots[0]];
    int page = pcb->requestedAddress / PAGE_SIZE;
    disk->frame = reserveFrame(table, frames, disk->slots[0], page, replacements, disk);
    unsigned long long service = DISK_NS + (disk->writeback ? DISK_NS : 0);
    pcb->eventWait = clockValue(clock) + service;
    if (verbose) logOSS("OSS: Disk start P%d frame %d at %llu ns; service %llu ns; due %llu ns\n",
                        pcb->simulatedPid, disk->frame, clockValue(clock),
                        service, pcb->eventWait);
}

static int enqueueFault(struct PCB table[], struct FrameTable frames[],
                        struct DiskQueue *disk, int slot, int address, int write,
                        const struct Clock *clock, unsigned long long *replacements)
{
    struct PCB *pcb = &table[slot];
    if (disk->count >= MAX_PROCESSES || pcb->blocked) return -1;
    pcb->blocked = 1;
    pcb->requestedAddress = address;
    pcb->requestedWrite = write;
    pcb->requestTime = clockValue(clock);
    pcb->eventWait = 0;
    disk->slots[disk->count++] = slot;
    if (disk->count > disk->peak) disk->peak = disk->count;
    if (verbose) logOSS("OSS: Blocking P%d; queued disk request at %llu ns; depth %d\n",
                        pcb->simulatedPid, pcb->requestTime, disk->count);
    if (disk->count == 1) startDisk(table, frames, disk, clock, replacements);
    return 0;
}

/* Validate queue/PCB membership and the in-flight frame reservation. */
static int verifyDisk(const struct PCB table[], const struct FrameTable frames[],
                      const struct DiskQueue *disk)
{
    if (disk->count < 0 || disk->count > MAX_PROCESSES) return -1;
    if (disk->count) {
        if (disk->frame < 0 || disk->frame >= FRAME_COUNT ||
            frames[disk->frame].occupied) return -1;
        if (disk->writeback != 0 && disk->writeback != 1) return -1;
    } else if (disk->frame != -1 || disk->writeback) return -1;
    int seen[MAX_PROCESSES] = {0};
    for (int i = 0; i < disk->count; ++i) {
        int p = disk->slots[i];
        if (p < 0 || p >= MAX_PROCESSES || seen[p]++) return -1;
        const struct PCB *pcb = &table[p];
        if (!pcb->occupied || !pcb->blocked || pcb->requestedAddress < 0 ||
            pcb->requestedAddress >= ADDRESS_LIMIT ||
            (pcb->requestedWrite != 0 && pcb->requestedWrite != 1) ||
            pcb->pageTable[pcb->requestedAddress / PAGE_SIZE] != -1 ||
            (i == 0 ? pcb->eventWait <= pcb->requestTime : pcb->eventWait != 0))
            return -1;
    }
    for (int p = 0; p < MAX_PROCESSES; ++p)
        if (table[p].blocked != (seen[p] != 0) ||
            (!seen[p] && (table[p].requestedAddress != -1 || table[p].eventWait)))
            return -1;
    return 0;
}

/* Check accounting at stable points, including outstanding I/O.
 * A reserved frame has no resident page; an evicted page is counted when
 * invalidated, not when its replacement finishes loading. */
static int verifyAccounting(const struct PCB table[],
                            const struct FrameTable frames[],
                            const struct DiskQueue *disk,
                            unsigned long long requests, unsigned long long reads,
                            unsigned long long writes, unsigned long long hits,
                            unsigned long long faults, unsigned long long grants,
                            unsigned long long replacements, unsigned long long reclaimed,
                            unsigned long long finishedAccesses, unsigned long long finishedTime,
                            int running, int launched, int completed, int limit)
{
    unsigned long long accesses = finishedAccesses, latency = finishedTime;
    unsigned long long dirty = 0;
    int live = 0;
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (!table[p].occupied) continue;
        ++live;
        accesses += table[p].accesses;
        latency += table[p].accessTime;
    }
    for (int f = 0; f < FRAME_COUNT; ++f)
        dirty += frames[f].occupied && frames[f].dirtyBit;
    return (live == running && running == launched - completed &&
            running >= 0 && running <= limit && disk->count <= running &&
            requests == reads + writes && requests == hits + faults &&
            requests == grants + (unsigned long long)disk->count &&
            faults == disk->completed + (unsigned long long)disk->count &&
            grants == hits + disk->completed && accesses == grants &&
            latency == disk->accessTime &&
            disk->completed == (unsigned long long)countOccupied(frames) + replacements + reclaimed &&
            disk->dirtySets == disk->dirtyClears + dirty && disk->dirtySets <= writes &&
            disk->dirtyEvictions == disk->diskWrites + (unsigned long long)disk->writeback &&
            disk->dirtyEvictions <= replacements) ? 0 : -1;
}

/* Advance to each due disk event within the tick, without rounding a 14 ms
 * operation up to 20 ms. Never move the simulated clock backwards. */
static int advanceWithDisk(struct PCB table[], struct FrameTable frames[],
                           struct DiskQueue *disk, struct Clock *clock,
                           unsigned long long target, int msgid,
                           unsigned long long *replacements,
                           unsigned long long *grants, int *peakFrames)
{
    while (disk->count && !stopRequested) {
        int slot = disk->slots[0];
        struct PCB *pcb = &table[slot];
        unsigned long long due = pcb->eventWait;
        if (due > target && due > clockValue(clock)) break;
        if (due > clockValue(clock)) incrementClock(clock, due - clockValue(clock));
        int address = pcb->requestedAddress, write = pcb->requestedWrite;
        int f = disk->frame;
        if (disk->writeback) ++disk->diskWrites;
        disk->writeback = 0;
        loadPage(table, frames, slot, address / PAGE_SIZE, f, ++disk->completed);
        int occupied = countOccupied(frames);
        if (occupied > *peakFrames) *peakFrames = occupied;
        if (verbose) logOSS("OSS: Disk complete P%d at %llu ns; unblocking\n",
                            pcb->simulatedPid, clockValue(clock));
        /* Remove the completed request before starting the next one. */
        --disk->count;
        for (int i = 0; i < disk->count; ++i) disk->slots[i] = disk->slots[i+1];
        disk->frame = -1;
        pcb->blocked = 0;
        pcb->eventWait = 0;
        pcb->requestedAddress = -1;
        pcb->requestedWrite = 0;
        if (grantAccess(pcb, &frames[f], clock, msgid, address, write,
                        pcb->requestTime, grants, disk) == -1) return -1;
        pcb->requestTime = 0;
        /* Service begins after the just-completed memory access. */
        if (disk->count) startDisk(table, frames, disk, clock, replacements);
    }
    if (target > clockValue(clock)) incrementClock(clock, target - clockValue(clock));
    return 0;
}

/* Check real elapsed time (implementation below). */
static int realElapsedAtLeast(const struct timespec *started, unsigned long long threshold);

/* Poll for a reply so a failed exec or dead child does not hang OSS.
 * A child reaped here is no longer eligible for cleanup's kill(). */
static int receiveReply(int q, pid_t expected, pid_t *child,
                        int *childStatus, struct Message *m)
{
    struct timespec started;
    if (clock_gettime(CLOCK_MONOTONIC, &started) == -1) return -1;
    while (!stopRequested) {
        int timedOut = realElapsedAtLeast(&started, REPLY_TIMEOUT_NS);
        if (timedOut < 0) return -1;
        if (timedOut) { errno = ETIMEDOUT; return -1; }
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
    unsigned long long finishedAccesses = 0, finishedTime = 0;
    unsigned long long finalTime = 0;
    int peakFrames = 0;
    struct DiskQueue disk = { .frame = -1 };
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
    logOSS("OSS: Assignment 6 Stage 9\n");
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
    printMemory(table, frames, &disk, clock);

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
fprintf(stderr,
        "DEBUG OSS: PID=%ld Child=%ld Queue=%d Message size=%zu\n",
        (long)getpid(),
        (long)child,
        msgid,
        (size_t)MESSAGE_SIZE);

fflush(stderr);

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
                int released = releaseFrames(table, frames, slot, &disk);
                reclaimed += (unsigned long long)released;
                logOSS("OSS: Reclaimed %d frames from P%d\n", released, pcb->simulatedPid);
                logOSS("OSS: P%d effective memory access time: %.2f ns (%llu accesses)\n",
                       pcb->simulatedPid, pcb->accesses ? (double)pcb->accessTime / pcb->accesses : 0.0,
                       pcb->accesses);
                finishedAccesses += pcb->accesses;
                finishedTime += pcb->accessTime;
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
                    if (enqueueFault(table, frames, &disk, slot, reply.address,
                                     reply.write, clock, &replacements) == -1) {
                        logOSS("OSS: Disk queue insertion failed\n"); failed = 1; goto cleanup;
                    }
                    /* No GRANTED yet: worker is waiting on msgrcv. */
                } else {
                    ++hits;
                    if (verbose) logOSS("OSS: Page hit for P%d page %d in frame %d\n",
                                        pcb->simulatedPid, page, frame);
                    if (grantAccess(pcb, &frames[frame], clock, msgid, reply.address,
                                    reply.write, now, &grants, &disk) == -1) {
                        perror("OSS GRANTED"); failed = 1; goto cleanup;
                    }
                }
            }
        }
        if (verifyMemory(table, frames) == -1 || verifyDisk(table, frames, &disk) == -1) {
            logOSS("OSS: Memory or disk queue invariant failed after dispatch\n");
            failed = 1; goto cleanup;
        }
        if (verifyAccounting(table, frames, &disk, requests, reads, writes, hits,
                             faults, grants, replacements, reclaimed, finishedAccesses,
                             finishedTime, running, launched, completed, maxSimultaneous) == -1) {
            logOSS("OSS: Accounting invariant failed\n");
            failed = 1; goto cleanup;
        }
        unsigned long long target = clockValue(clock) + TICK_NS;
        /* When all active workers are blocked, jump to the head deadline.
         * This is an I/O stall, not resource deadlock detection. */
        if (running > 0 && disk.count == running) {
            ++disk.allBlocked;
            unsigned long long due = table[disk.slots[0]].eventWait;
            logOSS("OSS: All processes blocked on disk I/O at %llu ns; advancing to head due %llu ns\n",
                   clockValue(clock), due);
            if (due > clockValue(clock)) target = due;
        }
        if (advanceWithDisk(table, frames, &disk, clock, target, msgid,
                            &replacements, &grants, &peakFrames) == -1) {
            perror("OSS disk completion"); failed = 1; goto cleanup;
        }
        if (verifyMemory(table, frames) == -1 || verifyDisk(table, frames, &disk) == -1) {
            logOSS("OSS: Memory or disk queue invariant failed after I/O\n");
            failed = 1; goto cleanup;
        }
        if (verifyAccounting(table, frames, &disk, requests, reads, writes, hits,
                             faults, grants, replacements, reclaimed, finishedAccesses,
                             finishedTime, running, launched, completed, maxSimultaneous) == -1) {
            logOSS("OSS: Accounting invariant failed\n");
            failed = 1; goto cleanup;
        }
        if (clockValue(clock) >= nextPrint) {
            printMemory(table, frames, &disk, clock);
            nextPrint = (clockValue(clock) / HALF_SECOND_NS + 1) * HALF_SECOND_NS;
        }
    }
    if (!stopRequested) {
        if (verifyEmptyMemory(table, frames) == -1 || disk.count != 0 ||
            verifyDisk(table, frames, &disk) == -1 || running != 0 || launched != completed)
            failed = 1;
        for (int p = 0; p < MAX_PROCESSES; ++p)
            if (table[p].occupied) failed = 1;
        if (!failed) {
            logOSS("OSS: All PCBs cleared; all %d frames are free\n", FRAME_COUNT);
            printMemory(table, frames, &disk, clock);
        } else logOSS("OSS: Final memory/PCB verification failed\n");
    }

cleanup:
    if (clock != (void *)-1) finalTime = clockValue(clock);
    if (failed) logOSS("OSS: Stopping after an error\n");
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
    if (!stopRequested && !failed &&
        (requests != reads + writes || requests != grants ||
         requests != hits + faults || replacements > faults ||
         grants != finishedAccesses || disk.accessTime != finishedTime)) {
        logOSS("OSS: Final access accounting failed\n");
        failed = 1;
    }
    /* Every loaded page is eventually evicted or reclaimed at normal exit. */
    if (!stopRequested && !failed &&
        (faults != replacements + reclaimed || faults != disk.completed ||
         disk.dirtyEvictions != disk.diskWrites || disk.dirtyEvictions > replacements ||
         disk.dirtySets != disk.dirtyClears || disk.dirtySets > writes)) {
        logOSS("OSS: Final disk/dirty-bit accounting failed\n");
        failed = 1;
    }
    logOSS("Simulation outcome: %s\n", stopRequested ? "Interrupted" : failed ? "Error" : "Normal completion");
    logOSS("Replacement policy: LRU; disk queue: FIFO\n");
    logOSS("Final simulated time: %llu:%09llu\n", finalTime / BILLION, finalTime % BILLION);
    logOSS("Worker launch limit reached: %s\n", launched >= totalWorkers ? "Yes" : "No");
    logOSS("Five-second launch cutoff reached: %s\n", launchClosed ? "Yes" : "No");
    logOSS("Workers launched: %d\n", launched);
    logOSS("Workers completed normally: %d\n", completed);
    logOSS("Peak simultaneous workers: %d\n", peakRunning);
    logOSS("Total memory requests: %llu\n", requests);
    logOSS("Total reads: %llu\n", reads);
    logOSS("Total writes: %llu\n", writes);
    logOSS("Total grants: %llu\n", grants);
    logOSS("Total access latency (ns): %llu\n", disk.accessTime);
    logOSS("Overall effective memory access time: %.2f ns\n", grants ? (double)disk.accessTime / grants : 0.0);
    logOSS("Total page hits: %llu\n", hits);
    logOSS("Total page faults: %llu\n", faults);
    logOSS("Total frame replacements: %llu\n", replacements);
    logOSS("Disk reads completed: %llu\n", disk.completed);
    logOSS("Dirty frame evictions: %llu\n", disk.dirtyEvictions);
    logOSS("Disk writebacks completed: %llu\n", disk.diskWrites);
    logOSS("Dirty bit sets (0->1): %llu\n", disk.dirtySets);
    logOSS("Dirty bit clears (1->0): %llu\n", disk.dirtyClears);
    logOSS("Total dirty bit flips: %llu\n", disk.dirtySets + disk.dirtyClears);
    logOSS("Peak disk queue depth: %d\n", disk.peak);
    logOSS("All-blocked I/O advances: %llu\n", disk.allBlocked);
    logOSS("Frames reclaimed on normal termination: %llu\n", reclaimed);
    logOSS("Peak occupied frames: %d\n", peakFrames);
    logOSS("Page fault percentage: %.2f%%\n",
           requests ? 100.0 * (double)faults / (double)requests : 0.0);
    if (!stopRequested && !failed) logOSS("OSS: Final accounting checks PASS\n");
    if (fflush(stdout) == EOF || ferror(stdout) ||
        fflush(logFile) == EOF || ferror(logFile)) failed = 1;
    logOSS("OSS: Stage 9 %s\n", stopRequested ? "INTERRUPTED" : failed ? "FAILED" : "PASS");
    if (fflush(stdout) == EOF || ferror(stdout)) failed = 1;
    if (ferror(logFile)) failed = 1;
    if (fclose(logFile) == EOF) { perror("fclose"); failed = 1; }
    return (failed || stopRequested) ? 1 : 0;

badOptions:
    fprintf(stderr, "Invalid command-line options\n");
    printHelp(argv[0]);
    return 1;
}
