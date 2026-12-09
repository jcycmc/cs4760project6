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
#define MEMORY_NS 100ULL
#define DISK_NS 14000000ULL
#define LAUNCH_CUTOFF_NS (5ULL * BILLION)
#define SAFETY_ALARM_SECONDS 15

struct PCB {
    int occupied;
    pid_t pid;
    int simulatedPid;
    unsigned long long startTime;
    int blocked;
    int pageTable[PAGE_COUNT];
    int requestedAddress, requestedWrite;
    unsigned long long requestOrder, requestTime, eventWait;
    unsigned long long accesses, accessTime;
};
struct FrameTable {
    int occupied, owner, page, dirtyBit;
    unsigned long long lastUsed;
};
/* Only the head of the FIFO queue is serviced by the disk. */
struct Device {
    int slot, frame;
    unsigned long long finish;
};
struct Statistics {
    unsigned long long reads, writes, hits, faults, completed, accessTime;
    unsigned long long replacements, dirtyEvictions, dirtyFlips, dirtySets;
    unsigned long long softWaits;
};
static volatile sig_atomic_t stopRequested = 0;
static FILE *logFile = NULL;
static int verbose = 1;

static void signalHandler(int sig) { stopRequested = sig; }
/* Retain dual OSS logging; no P5 line cap, since P6 requires periodic maps. */
static void logOSS(const char *fmt, ...)
{
    va_list args, copy;
    va_start(args, fmt);
    va_copy(copy, args);
    vfprintf(stdout, fmt, args);
    if (logFile) vfprintf(logFile, fmt, copy);
    va_end(copy);
    va_end(args);
    fflush(stdout);
    if (logFile) fflush(logFile);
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
    printf("Assignment 6, build stage %d; -q suppresses routine hit/request lines.\n", STAGE);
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
/* Nonblocking polling also notices an exec failure or an unexpectedly dead
 * worker, rather than waiting forever for a reply from a dead process. */
static int receiveReply(int q, pid_t pid, struct Message *m)
{
    while (!stopRequested) {
        ssize_t n = msgrcv(q, m, MESSAGE_SIZE, (long)getpid(), IPC_NOWAIT);
        if (n == (ssize_t)MESSAGE_SIZE && m->sender == pid) return 0;
        if (n >= 0) { errno = EPROTO; return -1; }
        if (errno == EINTR) continue;
        if (errno != ENOMSG) return -1;
#ifndef __CYGWIN__
        siginfo_t info = {0};
        if (waitid(P_PID, (id_t)pid, &info, WEXITED | WNOHANG | WNOWAIT) == -1) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (info.si_pid != 0) {
            /* A terminating worker can have sent its final reply just before exit. */
            n = msgrcv(q, m, MESSAGE_SIZE, (long)getpid(), IPC_NOWAIT);
            if (n == (ssize_t)MESSAGE_SIZE && m->sender == pid) return 0;
            errno = ECHILD; return -1;
        }
#endif
        struct timespec pause = { .tv_nsec = 100000L };
        nanosleep(&pause, NULL);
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
static void clearPCB(struct PCB *pcb)
{
    *pcb = (struct PCB){ .requestedAddress = -1 };
    for (int p = 0; p < PAGE_COUNT; ++p) pcb->pageTable[p] = -1;
}
static void clearFrame(struct FrameTable *frame, struct Statistics *stats)
{
    if (frame->dirtyBit) ++stats->dirtyFlips;
    *frame = (struct FrameTable){ .owner = -1, .page = -1 };
}
/* Stage 5: verify both directions of every page-to-frame mapping. */
static int verifyMemory(const struct PCB table[], const struct FrameTable frames[])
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
        if (!frames[f].occupied) {
            if (frames[f].owner != -1 || frames[f].page != -1 || frames[f].dirtyBit)
                return -1;
            continue;
        }
        int p = frames[f].owner, page = frames[f].page;
        if (p < 0 || p >= MAX_PROCESSES || page < 0 || page >= PAGE_COUNT ||
            !table[p].occupied || table[p].pageTable[page] != f) return -1;
    }
    return 0;
}
static void printTables(const struct PCB table[], const struct FrameTable frames[],
                        const struct Clock *clock, const struct Device *disk)
{
    logOSS("OSS PID:%ld SysClockS:%u SysClockNano:%09u\n",
           (long)getpid(), clock->seconds, clock->nanoseconds);
    logOSS("Slot Occupied SimPID ActualPID Blocked Address EventDue(ns)\n");
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (!table[p].occupied) continue;
        logOSS("%4d %8d %6d %9ld %7d %7d %llu\n", p, table[p].occupied,
               table[p].simulatedPid, (long)table[p].pid, table[p].blocked,
               table[p].requestedAddress, table[p].eventWait);
    }
    logOSS("Current memory layout at %u:%09u\n", clock->seconds, clock->nanoseconds);
    logOSS("Frame Occupied Dirty Process Page LRUs LRUn\n");
    for (int f = 0; f < FRAME_COUNT; ++f) {
        const struct FrameTable *fr = &frames[f];
        logOSS("%5d %8s %5d %7d %4d %llu %09llu\n", f,
               disk->slot >= 0 && disk->frame == f ? "I/O" : fr->occupied ? "Yes" : "No",
               fr->dirtyBit, fr->occupied ? table[fr->owner].simulatedPid : -1,
               fr->page, fr->lastUsed / BILLION, fr->lastUsed % BILLION);
    }
    for (int p = 0; p < MAX_PROCESSES; ++p) {
        if (!table[p].occupied) continue;
        logOSS("P%d page table: [", table[p].simulatedPid);
        for (int page = 0; page < PAGE_COUNT; ++page) logOSS(" %d", table[p].pageTable[page]);
        logOSS(" ]\n");
    }
    logOSS("Processes blocked on disk (FIFO order):\n");
    unsigned long long previous = 0;
    int count = 0;
    for (;;) {
        int chosen = -1;
        for (int p = 0; p < MAX_PROCESSES; ++p)
            if (table[p].occupied && table[p].blocked && table[p].requestOrder > previous &&
                (chosen < 0 || table[p].requestOrder < table[chosen].requestOrder)) chosen = p;
        if (chosen < 0) break;
        logOSS("P%d %s address %d (%s)\n", table[chosen].simulatedPid,
               table[chosen].requestedWrite ? "write" : "read", table[chosen].requestedAddress,
               chosen == disk->slot ? "in service" : "queued");
        previous = table[chosen].requestOrder; ++count;
    }
    if (!count) logOSS("None\n");
}
/* Stage 8: free frame first; otherwise choose the least recently used frame.
 * Stages 5-7 use the first occupied frame as a temporary replacement policy. */
static int chooseFrame(const struct FrameTable frames[])
{
    for (int f = 0; f < FRAME_COUNT; ++f)
        if (!frames[f].occupied) return f;
    int chosen = 0;
    if (STAGE >= 8)
        for (int f = 1; f < FRAME_COUNT; ++f)
            if (frames[f].lastUsed < frames[chosen].lastUsed) chosen = f;
    return chosen;
}
static unsigned long long evictFrame(struct PCB table[], struct FrameTable frames[],
                                     int f, struct Statistics *stats)
{
    unsigned long long extra = 0;
    if (frames[f].occupied) {
        struct FrameTable *fr = &frames[f];
        logOSS("OSS: Clearing frame %d (%s victim P%d page %d, last use %llu:%09llu)\n",
               f, STAGE >= 8 ? "LRU" : "temporary", table[fr->owner].simulatedPid,
               fr->page, fr->lastUsed / BILLION, fr->lastUsed % BILLION);
        table[fr->owner].pageTable[fr->page] = -1;
        ++stats->replacements;
        if (fr->dirtyBit) {
            ++stats->dirtyEvictions;
            if (STAGE >= 7) {
                extra = DISK_NS;
                logOSS("OSS: Dirty bit of frame %d set; adding 14 ms disk write\n", f);
            }
        }
        clearFrame(fr, stats);
    }
    return extra;
}
static void installPage(struct PCB table[], struct FrameTable frames[], int p, int page, int f)
{
    frames[f] = (struct FrameTable){ .occupied = 1, .owner = p, .page = page };
    table[p].pageTable[page] = f;
    logOSS("OSS: Swapped in P%d page %d into frame %d\n", table[p].simulatedPid, page, f);
}
static void touchFrame(struct FrameTable *frame, int write, unsigned long long now,
                       struct Statistics *stats)
{
    frame->lastUsed = now;
    if (write && !frame->dirtyBit) {
        frame->dirtyBit = 1;
        ++stats->dirtyFlips;
        ++stats->dirtySets;
    }
}
static int finishAccess(struct PCB *pcb, struct FrameTable *frame, struct Clock *clock,
                        int msgid, int address, int write, unsigned long long started,
                        struct Statistics *stats)
{
    incrementClock(clock, MEMORY_NS);
    unsigned long long now = clockValue(clock);
    if (frame) touchFrame(frame, write, now, stats);
    unsigned long long elapsed = now - started;
    ++pcb->accesses; pcb->accessTime += elapsed;
    ++stats->completed; stats->accessTime += elapsed;
    return sendMessage(msgid, pcb->pid, GRANTED, address, write);
}
/* Stage 6: choose oldest blocked PCB. The disk performs only one request
 * at a time; eviction and reservation occur at the start of disk service. */
static void startDevice(struct PCB table[], struct FrameTable frames[],
                        struct Device *disk, const struct Clock *clock,
                        struct Statistics *stats)
{
    if (disk->slot >= 0) return;
    int chosen = -1;
    for (int p = 0; p < MAX_PROCESSES; ++p)
        if (table[p].occupied && table[p].blocked &&
            (chosen < 0 || table[p].requestOrder < table[chosen].requestOrder)) chosen = p;
    if (chosen < 0) return;
    int f = chooseFrame(frames);
    unsigned long long delay = DISK_NS + evictFrame(table, frames, f, stats);
    *disk = (struct Device){ .slot = chosen, .frame = f, .finish = clockValue(clock) + delay };
    table[chosen].eventWait = disk->finish;
    logOSS("OSS: Disk starting P%d page %d in frame %d; service %llu ns\n",
           table[chosen].simulatedPid, table[chosen].requestedAddress / PAGE_SIZE, f, delay);
}
/* Advance through exact disk completion times even if the 10 ms scheduler
 * tick crosses an event. This prevents artificial disk service inflation. */
static int advanceTime(struct PCB table[], struct FrameTable frames[], struct Device *disk,
                       struct Clock *clock, int msgid, unsigned long long ns,
                       struct Statistics *stats)
{
    unsigned long long target = clockValue(clock) + ns;
    while (disk->slot >= 0 && disk->finish <= target) {
        if (disk->finish > clockValue(clock)) incrementClock(clock, disk->finish - clockValue(clock));
        int p = disk->slot, f = disk->frame;
        struct PCB *pcb = &table[p];
        int address = pcb->requestedAddress, write = pcb->requestedWrite;
        installPage(table, frames, p, address / PAGE_SIZE, f);
        pcb->blocked = 0; pcb->requestedAddress = -1; pcb->eventWait = 0;
        pcb->requestOrder = 0; pcb->requestedWrite = 0;
        logOSS("OSS: Unblocking P%d; address %d %s complete at %u:%09u\n",
               pcb->simulatedPid, address, write ? "write" : "read", clock->seconds, clock->nanoseconds);
        if (finishAccess(pcb, &frames[f], clock, msgid, address, write, pcb->requestTime, stats) == -1)
            return -1;
        *disk = (struct Device){ .slot = -1, .frame = -1 };
        startDevice(table, frames, disk, clock, stats);
    }
    if (clockValue(clock) < target) incrementClock(clock, target - clockValue(clock));
    return 0;
}
static int handleRequest(struct PCB table[], struct FrameTable frames[], struct Device *disk,
                         int slot, const struct Message *reply, struct Clock *clock,
                         int msgid, unsigned long long *sequence, struct Statistics *stats)
{
    struct PCB *pcb = &table[slot];
    int address = reply->address, write = reply->write;
    if (address < 0 || address >= ADDRESS_LIMIT || (write != 0 && write != 1)) {
        errno = EPROTO; return -1;
    }
    if (write) ++stats->writes; else ++stats->reads;
    unsigned long long now = clockValue(clock);
    if (verbose) logOSS("OSS: P%d requesting %s of address %d at %u:%09u\n",
                       pcb->simulatedPid, write ? "write" : "read", address,
                       clock->seconds, clock->nanoseconds);
    if (STAGE < 5) {
        ++stats->hits;
        logOSS("OSS: P%d address %d granted (paging not yet enabled)\n", pcb->simulatedPid, address);
        return finishAccess(pcb, NULL, clock, msgid, address, write, now, stats);
    }
    int page = address / PAGE_SIZE, f = pcb->pageTable[page];
    if (f >= 0) {
        ++stats->hits;
        if (verbose) logOSS("OSS: Address %d in frame %d, %s for P%d\n", address, f,
                           write ? "writing data" : "giving data", pcb->simulatedPid);
        return finishAccess(pcb, &frames[f], clock, msgid, address, write, now, stats);
    }
    ++stats->faults;
    logOSS("OSS: Address %d for P%d is not in a frame, pagefault\n", address, pcb->simulatedPid);
    if (STAGE == 5) {
        f = chooseFrame(frames);
        (void)evictFrame(table, frames, f, stats);
        installPage(table, frames, slot, page, f);
        return finishAccess(pcb, &frames[f], clock, msgid, address, write, now, stats);
    }
    /* No reply: worker sleeps in msgrcv until the disk request completes. */
    pcb->blocked = 1; pcb->requestedAddress = address; pcb->requestedWrite = write;
    pcb->requestTime = now; pcb->requestOrder = ++*sequence;
    startDevice(table, frames, disk, clock, stats);
    return 0;
}
static void releaseAll(struct PCB *pcb, struct FrameTable frames[], struct Statistics *stats)
{
    int count = 0;
    for (int page = 0; page < PAGE_COUNT; ++page) {
        int f = pcb->pageTable[page];
        if (f >= 0) {
            clearFrame(&frames[f], stats);
            pcb->pageTable[page] = -1; ++count;
        }
    }
    logOSS("OSS: Released %d frames from P%d\n", count, pcb->simulatedPid);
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
            if (parseNumber(optarg, 1, 1000000, &value) || value != (double)(int)value)
                goto badOptions;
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
    if (maxSimultaneous > MAX_SIMULTANEOUS) maxSimultaneous = MAX_SIMULTANEOUS;
    if (maxSimultaneous > totalWorkers) maxSimultaneous = totalWorkers;
    if (STAGE == 2 || STAGE == 3) totalWorkers = maxSimultaneous = 1;
    logFile = fopen(filename, "w");
    if (!logFile) { perror("fopen"); return 1; }
    struct PCB table[MAX_PROCESSES];
    struct FrameTable frames[FRAME_COUNT] = {0};
    struct Statistics stats = {0};
    struct Device disk = { .slot = -1, .frame = -1 };
    for (int p = 0; p < MAX_PROCESSES; ++p) clearPCB(&table[p]);
    for (int f = 0; f < FRAME_COUNT; ++f) clearFrame(&frames[f], &stats);
    struct Clock *clock = (void *)-1;
    int shmid = -1, msgid = -1, failed = 0;
    int launched = 0, running = 0, completed = 0;
    unsigned long long nextLaunch = 0, nextPrint = HALF_SECOND_NS;
    unsigned long long interval = (unsigned long long)(launchInterval * BILLION);
    unsigned long long requestSequence = 0;
    unsigned long long maximum = (unsigned long long)(maxWorkerTime * BILLION);
    srand((unsigned int)time(NULL) ^ (unsigned int)getpid());
    struct sigaction sa = {0};
    sa.sa_handler = signalHandler;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGINT, &sa, NULL) == -1 || sigaction(SIGTERM, &sa, NULL) == -1 ||
        sigaction(SIGALRM, &sa, NULL) == -1) {
        perror("sigaction"); failed = 1; goto cleanup;
    }
    alarm(SAFETY_ALARM_SECONDS);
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
    if (setenv(SHM_ENV, id, 1) == -1) { perror("setenv"); failed = 1; goto cleanup; }
    snprintf(id, sizeof(id), "%d", msgid);
    if (setenv(MSG_ENV, id, 1) == -1) { perror("setenv"); failed = 1; goto cleanup; }
    logOSS("OSS starting PID:%ld stage %d -n %d -s %d -t %.3f -i %.3f\n",
           (long)getpid(), STAGE, totalWorkers, maxSimultaneous, maxWorkerTime, launchInterval);
    logOSS("OSS: Shared memory ID %d; message queue ID %d\n", shmid, msgid);
    if (STAGE == 1) {
        incrementClock(clock, TICK_NS);
        logOSS("OSS: Shared clock test %u:%09u\n", clock->seconds, clock->nanoseconds);
        goto cleanup;
    }
    printTables(table, frames, clock, &disk);
    /* Retained from Assignment 5: launch, select runnable PCB round-robin,
     * send a dispatch, receive a response, then advance simulated time. */
    int nextSlot = 0;
    while (!stopRequested && (running > 0 ||
           (launched < totalWorkers && !realElapsedAtLeast(&realStart, LAUNCH_CUTOFF_NS)))) {
        unsigned long long now = clockValue(clock);
        if (launched < totalWorkers && running < maxSimultaneous && now >= nextLaunch &&
            !realElapsedAtLeast(&realStart, LAUNCH_CUTOFF_NS)) {
            int slot = findFreePCB(table);
            if (slot < 0) { failed = 1; break; }
            double fraction = (double)rand() / ((double)RAND_MAX + 1.0);
            unsigned long long duration = (unsigned long long)(fraction * (long double)maximum);
            char durationText[32];
            snprintf(durationText, sizeof(durationText), "%llu", duration);
            fflush(NULL);
            pid_t pid = fork();
            if (pid == -1) { perror("fork"); failed = 1; break; }
            if (pid == 0) {
                if (shmdt(clock) == -1) { perror("child shmdt"); _exit(1); }
                execl("./user_proc", "./user_proc", durationText, (char *)NULL);
                perror("execl user_proc"); _exit(1);
            }
            clearPCB(&table[slot]);
            table[slot].occupied = 1; table[slot].pid = pid;
            table[slot].simulatedPid = launched + 1; table[slot].startTime = now;
            ++launched; ++running;
            nextLaunch = now + interval;
            struct Message ready = {0};
            if (receiveReply(msgid, pid, &ready) == -1 || ready.status != READY) {
                if (!stopRequested) { logOSS("OSS: READY exchange failed\n"); failed = 1; }
                break;
            }
            logOSS("OSS: P%d PID %ld ready; lifetime %llu ns\n", table[slot].simulatedPid,
                   (long)pid, duration);
        }
        /* I/O events are handled as the clock advances, including when idle. */
        int slot = -1;
        for (int step = 0; step < MAX_PROCESSES; ++step) {
            int candidate = (nextSlot + step) % MAX_PROCESSES;
            if (table[candidate].occupied && !table[candidate].blocked) {
                slot = candidate; nextSlot = (candidate + 1) % MAX_PROCESSES; break;
            }
        }
        if (slot >= 0) {
            struct PCB *pcb = &table[slot];
            pid_t pid = pcb->pid;
            struct Message reply = {0};
            if (sendMessage(msgid, pid, DISPATCH, -1, 0) == -1 ||
                receiveReply(msgid, pid, &reply) == -1) {
                if (!stopRequested) { perror("OSS worker exchange"); failed = 1; }
                break;
            }
            if (reply.status == TERMINATED) {
                int status = 0;
                pid_t waited;
                do { waited = waitpid(pid, &status, 0); }
                while (waited == -1 && errno == EINTR && !stopRequested);
                if (waited != pid) {
                    if (!stopRequested) { perror("waitpid"); failed = 1; }
                    break;
                }
                if (!WIFEXITED(status) || WEXITSTATUS(status)) failed = 1;
                logOSS("OSS: P%d terminated at %u:%09u; accesses %llu; effective memory access time %.2f ns\n",
                       pcb->simulatedPid, clock->seconds, clock->nanoseconds, pcb->accesses,
                       pcb->accesses ? (double)pcb->accessTime / (double)pcb->accesses : 0.0);
                releaseAll(pcb, frames, &stats);
                clearPCB(pcb); --running;
                if (!failed) ++completed;
                else break;
            } else if (reply.status == REQUEST) {
                if (handleRequest(table, frames, &disk, slot, &reply, clock, msgid,
                                  &requestSequence, &stats) == -1) {
                    if (!stopRequested) { perror("OSS memory request"); failed = 1; }
                    break;
                }
            } else {
                logOSS("OSS: Unexpected worker status %d\n", reply.status);
                failed = 1; break;
            }
        }
        /* All live processes waiting is not resource deadlock. Advance to the
         * head's completion instead of killing a victim. Check after dispatch
         * too, because the last runnable worker may have just faulted. */
        int blocked = 0;
        for (int p = 0; p < MAX_PROCESSES; ++p)
            if (table[p].occupied && table[p].blocked) ++blocked;
        if (running > 0 && blocked == running && disk.slot >= 0) {
            ++stats.softWaits;
            logOSS("OSS: All %d processes blocked on disk (soft wait); advancing to next completion\n", running);
            now = clockValue(clock);
            unsigned long long delta = disk.finish > now ? disk.finish - now : 0;
            if (advanceTime(table, frames, &disk, clock, msgid, delta, &stats) == -1) {
                if (!stopRequested) { perror("OSS disk completion"); failed = 1; }
                break;
            }
        }
        if (advanceTime(table, frames, &disk, clock, msgid, TICK_NS, &stats) == -1) {
            if (!stopRequested) { perror("OSS disk completion"); failed = 1; }
            break;
        }
        if (verifyMemory(table, frames) == -1) {
            logOSS("OSS: Page/frame mapping invariant failed\n"); failed = 1; break;
        }
        if (clockValue(clock) >= nextPrint) {
            printTables(table, frames, clock, &disk);
            nextPrint = (clockValue(clock) / HALF_SECOND_NS + 1) * HALF_SECOND_NS;
        }
    }
    if (!failed && !stopRequested) {
        if (running != 0 || disk.slot != -1 || stats.completed != stats.reads + stats.writes ||
            stats.hits + stats.faults != stats.reads + stats.writes) {
            logOSS("OSS: Final accounting invariant failed\n"); failed = 1;
        }
        for (int f = 0; f < FRAME_COUNT; ++f)
            if (frames[f].occupied) { logOSS("OSS: Frame leak %d\n", f); failed = 1; }
        printTables(table, frames, clock, &disk);
    }
cleanup:
    if (stopRequested) logOSS("OSS: Shutdown requested by signal %d\n", stopRequested);
    if (failed) logOSS("OSS: Stopping after an error\n");
    if (msgid != -1 && msgctl(msgid, IPC_RMID, NULL) == -1) {
        perror("msgctl IPC_RMID"); failed = 1;
    }
    for (int p = 0; p < MAX_PROCESSES; ++p)
        if (table[p].occupied && kill(table[p].pid, SIGKILL) == -1 && errno != ESRCH) {
            perror("kill"); failed = 1;
        }
    for (;;) {
        if (waitpid(-1, NULL, 0) > 0) continue;
        if (errno == EINTR) continue;
        if (errno != ECHILD) { perror("waitpid cleanup"); failed = 1; }
        break;
    }
    alarm(0);
    if (clock != (void *)-1 && shmdt(clock) == -1) { perror("shmdt"); failed = 1; }
    if (shmid != -1 && shmctl(shmid, IPC_RMID, NULL) == -1) { perror("shmctl IPC_RMID"); failed = 1; }
    logOSS("OSS PID:%ld Terminating\n", (long)getpid());
    logOSS("Workers launched: %d\nWorkers completed normally: %d\n", launched, completed);
    logOSS("Total memory requests: %llu\nCompleted memory accesses: %llu\n", stats.reads + stats.writes, stats.completed);
    logOSS("Total page faults: %llu\nTotal reads: %llu\nTotal writes: %llu\n", stats.faults, stats.reads, stats.writes);
    logOSS("Page hits: %llu\nPage replacements: %llu\nDirty page evictions: %llu\n", stats.hits, stats.replacements, stats.dirtyEvictions);
    logOSS("Dirty bit flips (both directions): %llu\nDirty bit sets (0 to 1): %llu\n", stats.dirtyFlips, stats.dirtySets);
    logOSS("Percentage of page faults: %.2f%%\n", stats.reads + stats.writes ?
           100.0 * (double)stats.faults / (double)(stats.reads + stats.writes) : 0.0);
    logOSS("Effective memory access time: %.2f ns\nAll-blocked soft waits: %llu\n",
           stats.completed ? (double)stats.accessTime / (double)stats.completed : 0.0, stats.softWaits);
    if (fclose(logFile) == EOF) { perror("fclose"); failed = 1; }
    return (failed || stopRequested) ? 1 : 0;
badOptions:
    fprintf(stderr, "Invalid command-line options\n");
    printHelp(argv[0]); return 1;
}
