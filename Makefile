CC = gcc
CFLAGS = -Wall -Wextra -Wpedantic -std=c11 -O2

all: oss user_proc

oss: oss.o
	$(CC) $(CFLAGS) -o oss oss.o -lm

user_proc: worker.o
	$(CC) $(CFLAGS) -o user_proc worker.o -lm

oss.o: oss.c ipc.h
	$(CC) $(CFLAGS) -c oss.c -o oss.o

worker.o: worker.c ipc.h      
	$(CC) $(CFLAGS) -c worker.c -o worker.o
clean:
	rm -f oss user_proc oss.o worker.o

.PHONY: all clean
