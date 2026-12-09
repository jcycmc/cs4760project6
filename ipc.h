#ifndef IPC_H
#define IPC_H

#include <sys/types.h>
#define BILLION 1000000000ULL
#define MAX_PROCESSES 20
#define MAX_SIMULTANEOUS 18
#define PAGE_SIZE 1024
#define PAGE_COUNT 32
#define FRAME_COUNT 64
#define ADDRESS_LIMIT (PAGE_SIZE * PAGE_COUNT)
#define SHM_ENV "OSS_SHMID"
#define MSG_ENV "OSS_MSGID"

enum { READY = 1, DISPATCH, REQUEST, GRANTED, TERMINATED, SHUTDOWN };
struct Clock { unsigned int seconds, nanoseconds; };
struct Message {
    long mtype;
    pid_t sender;
    int status;
    int address;
    int write;
    unsigned long long observedTime; 
};
#define MESSAGE_SIZE (sizeof(struct Message) - sizeof(long))
#endif
