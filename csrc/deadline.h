/* Job deadlines for the long-running tools.

   GOL_DENSITY_DEADLINE (epoch seconds) is when the batch system will stop the job; the tools stop
   GOL_DENSITY_RESERVE seconds earlier (default 900: time to write the checkpoint and for the
   Python side to record the outcome), write a checkpoint and exit with EXIT_INTERRUPTED.  Running
   the same command again resumes from the checkpoint.  Without the variable nothing changes. */
#ifndef GOL_DEADLINE_H
#define GOL_DEADLINE_H
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define EXIT_INTERRUPTED 3

static time_t stop_at_from_env(void) {
    const char *d = getenv("GOL_DENSITY_DEADLINE"), *r = getenv("GOL_DENSITY_RESERVE");
    if (!d || !*d) return 0;
    long reserve = (r && *r) ? atol(r) : 900;
    return (time_t)(atoll(d) - reserve);
}

/* for tests: GOL_DENSITY_TEST_STOP=WHAT:N makes a tool stop at step N of WHAT as if the deadline
   had come (WHAT: "tasks", "sweep", "pass", "converged"); -1 when not set for WHAT */
static long test_stop(const char *what) {
    const char *t = getenv("GOL_DENSITY_TEST_STOP");
    size_t n = 0;
    while (what[n]) n++;
    if (!t) return -1;
    for (size_t i = 0; i < n; i++) if (t[i] != what[i]) return -1;
    return t[n] == ':' ? atol(t + n + 1) : -1;
}

/* write n bytes, or exit: a short checkpoint must not be mistaken for a good one */
static void write_all(FILE *f, const void *p, size_t size, size_t n, const char *what) {
    if (fwrite(p, size, n, f) != n) { fprintf(stderr, "cannot write %s\n", what); exit(1); }
}
static void read_all(FILE *f, void *p, size_t size, size_t n, const char *what) {
    if (fread(p, size, n, f) != n) { fprintf(stderr, "cannot read %s\n", what); exit(1); }
}
#endif
