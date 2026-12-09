#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sys/msg.h>
#include <sys/shm.h>
#include <unistd.h>
#include "ipc.h"

static int sendMessage(int q, pid_t parent, int status, int address, int write,
                       unsigned long long observedTime)
{
    struct Message m = { .mtype = (long)parent, .sender = getpid(),
                         .status = status, .address = address, .write = write,
                         .observedTime = observedTime };
    while (msgsnd(q, &m, MESSAGE_SIZE, 0) == -1) {
        if (errno != EINTR) return -1;
    }
    return 0;
}
static int receiveMessage(int q, pid_t parent, struct Message *m)
{
    ssize_t n;
    do { n = msgrcv(q, m, MESSAGE_SIZE, (long)getpid(), 0); }
    while (n == -1 && errno == EINTR);
    if (n == -1 && (errno == EIDRM || errno == EINVAL)) return 1;
    if (n != (ssize_t)MESSAGE_SIZE || m->sender != parent) return -1;
    return 0;
}
static unsigned long long clockValue(const struct Clock *c)
{
    return (unsigned long long)c->seconds * BILLION + c->nanoseconds;
}
static int parseId(const char *text, int *out)
{
    char *end;
    errno = 0;
    long value = strtol(text, &end, 10);
    if (errno || end == text || *end || value < 0 || value > 2147483647L)
        return -1;
    *out = (int)value;
    return 0;
}
int main(int argc, char **argv)
{
    if (argc != 2) {
        fprintf(stderr, "user_proc: expected lifetime in nanoseconds\n");
        return 1;
    }
    char *end;
    errno = 0;
    unsigned long long lifetime = strtoull(argv[1], &end, 10);
    if (errno || end == argv[1] || *end || argv[1][0] == '-') return 1;

    fprintf(stderr, "DEBUG: Worker started, PID=%ld\n",
        (long)getpid());

const char *shmText = getenv(SHM_ENV);
const char *msgText = getenv(MSG_ENV);

fprintf(stderr, "DEBUG: SHMID=%s MSGID=%s\n",
        shmText ? shmText : "NULL",
        msgText ? msgText : "NULL");

int shmid, msgid;

if (!shmText || !msgText ||
    parseId(shmText, &shmid) ||
    parseId(msgText, &msgid)) {
    fprintf(stderr, "DEBUG: Invalid IPC environment\n");
    return 1;
}

fprintf(stderr, "DEBUG: Attaching shared memory %d\n",
        shmid);

struct Clock *clock = shmat(shmid, NULL, SHM_RDONLY);

if (clock == (void *)-1) {
    perror("user_proc shmat");
    return 1;
}

fprintf(stderr, "DEBUG: Shared memory attached\n");

pid_t parent = getppid();
int failed = 0;

unsigned long long start = clockValue(clock);

fprintf(stderr,
        "DEBUG: Worker PID=%ld Parent PID=%ld Queue=%d\n",
        (long)getpid(), (long)parent, msgid);

fprintf(stderr,
        "DEBUG: Message size=%zu Start time=%llu\n",
        (size_t)MESSAGE_SIZE, start);

srand((unsigned int)time(NULL) ^
      ((unsigned int)getpid() * 2654435761U));

fprintf(stderr, "DEBUG: Sending READY message\n");
fflush(stderr);

if (sendMessage(msgid, parent, READY, -1, 0, start) == -1) {
    perror("user_proc READY");
    failed = 1;
    goto cleanup;
}

fprintf(stderr, "DEBUG: READY successfully sent\n");
fflush(stderr);

    for (;;) {
        struct Message msg = {0};
        int rc = receiveMessage(msgid, parent, &msg);
        if (rc != 0) { failed = rc < 0; break; }
        if (msg.status == SHUTDOWN) break;
        if (msg.status != DISPATCH) { failed = 1; break; }
        unsigned long long now = clockValue(clock);
        if (now - start >= lifetime) {
            if (sendMessage(msgid, parent, TERMINATED, -1, 0, now) == -1) {
                perror("user_proc TERMINATED"); failed = 1;
            }
            break;
        }

        /* Choose a logical page, an offset, and a read/write operation. */
        int page = rand() % PAGE_COUNT;
        int offset = rand() % PAGE_SIZE;
        int address = page * PAGE_SIZE + offset;
        int write = (rand() % 100) >= 70;
        if (sendMessage(msgid, parent, REQUEST, address, write, now) == -1) {
            perror("user_proc REQUEST"); failed = 1; break;
        }

        /* Do not issue another request until OSS grants this access. */
        rc = receiveMessage(msgid, parent, &msg);
        if (rc != 0) { failed = rc < 0; break; }
        if (msg.status == SHUTDOWN) break;
        if (msg.status != GRANTED || msg.address != address ||
            msg.write != write) {
            fprintf(stderr, "user_proc: invalid memory grant\n");
            failed = 1; break;
        }
    }
cleanup:
    if (shmdt(clock) == -1) { perror("user_proc shmdt"); failed = 1; }
    return failed;
}
