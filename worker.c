#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sys/msg.h>
#include <sys/shm.h>
#include <unistd.h>
#include "ipc.h"

static int sendMessage(int q, pid_t parent, int status, int resource)
{
    struct Message m = { .mtype = (long)parent, .sender = getpid(),
                         .status = status, .resource = resource };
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
static int chooseResource(const int held[], int wantRequest)
{
    int eligible[RESOURCE_CLASSES], count = 0;
    for (int r = 0; r < RESOURCE_CLASSES; ++r) {
        if ((wantRequest && held[r] < INSTANCES_PER_RESOURCE) ||
            (!wantRequest && held[r] > 0))
            eligible[count++] = r;
    }
    return count ? eligible[rand() % count] : -1;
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
    if (errno || end == argv[1] || *end) return 1;
    const char *shmText = getenv(SHM_ENV), *msgText = getenv(MSG_ENV);
    int shmid, msgid;
    if (!shmText || !msgText || parseId(shmText, &shmid) ||
        parseId(msgText, &msgid)) return 1;
    struct Clock *clock = shmat(shmid, NULL, SHM_RDONLY);
    if (clock == (void *)-1) { perror("user_proc shmat"); return 1; }
    pid_t parent = getppid();
    int failed = 0, held[RESOURCE_CLASSES] = {0};
    unsigned long long start = clockValue(clock);
    srand((unsigned int)time(NULL) ^ ((unsigned int)getpid() * 2654435761U));
    if (sendMessage(msgid, parent, READY, -1) == -1) {
        failed = 1; goto cleanup;
    }
    for (;;) {
        struct Message msg = {0};
        int rc = receiveMessage(msgid, parent, &msg);
        if (rc != 0) { failed = rc < 0; break; }
        if (msg.status == SHUTDOWN) break;
        if (msg.status != DISPATCH) { failed = 1; break; }
        unsigned long long now = clockValue(clock);
        if (now - start >= lifetime) {
            if (sendMessage(msgid, parent, TERMINATED, -1) == -1)
                failed = 1;
            break;
        }
        /* Prefer requests 70% of the time, subject to legal choices. */
        int wantRequest = (rand() % 100) < 70;
        int r = chooseResource(held, wantRequest);
        if (r == -1) {
            wantRequest = !wantRequest;
            r = chooseResource(held, wantRequest);
        }
        if (r == -1) { failed = 1; break; }
        int action = wantRequest ? REQUEST : RELEASE;
        if (sendMessage(msgid, parent, action, r) == -1) {
            failed = 1; break;
        }
        rc = receiveMessage(msgid, parent, &msg);
        if (rc != 0) { failed = rc < 0; break; }
        if (msg.status == SHUTDOWN) break;
        if (msg.resource != r ||
            (wantRequest && msg.status != GRANTED) ||
            (!wantRequest && msg.status != RELEASE)) {
            failed = 1; break;
        }
        held[r] += wantRequest ? 1 : -1;
    }
cleanup:
    if (shmdt(clock) == -1) { perror("user_proc shmdt"); failed = 1; }
    return failed;
}

