#ifndef IPC_H
#define IPC_H

#include <sys/types.h>

#define BILLION 1000000000ULL
#define MAX_PROCESSES 18

#define RESOURCE_CLASSES 5
#define INSTANCES_PER_RESOURCE 5

#define SHM_ENV "OSS_SHMID"
#define MSG_ENV "OSS_MSGID"

enum {
    READY = 1,
    DISPATCH,
    REQUEST,
    GRANTED,
    RELEASE,
    TERMINATED,
    SHUTDOWN
};

struct Clock {
    unsigned int seconds;
    unsigned int nanoseconds;
};

struct Message {
    long mtype;
    pid_t sender;
    int status;
    int resource;
};

#define MESSAGE_SIZE \
    (sizeof(struct Message) - sizeof(long))

#endif
