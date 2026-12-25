#define _POSIX_C_SOURCE 200809L
/*
 * dpll_scaling.c — empirical hardness scaling of random 3-SAT at the phase
 * transition (ratio 4.26), solved with a classical counter-based DPLL solver
 * (unit propagation to fixpoint, most-occurrences branching).
 *
 * Soundness/completeness notes: unit propagation recomputes clause
 * satisfaction flags from the current partial assignment at every iteration,
 * so no stale state can create spurious conflicts or missed units; branching
 * explores both polarities of the chosen variable, so the solver is a
 * complete decision procedure (up to the decision limit).
 *
 * Output: CSV on stdout: n,ratio,seed,instance,sat,decisions,time_ms
 * ('sat' is 1/0/-1; -1 means the decision limit was hit)
 * Metadata (host, compiler, date) is printed as '#' comments.
 *
 * Build: gcc -O2 -std=c11 -Wall -o dpll dpll.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* xorshift64* PRNG — deterministic for a fixed binary and seed. */
static unsigned long long rng_state;
static unsigned long long rng_next(void) {
    unsigned long long x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}
static unsigned rng_below(unsigned n) { return (unsigned)(rng_next() % n); }

#define MAXV 64
#define MAXC 512

static int clauses[MAXC][3];
static int num_clauses;

static int occ_count[2 * MAXV];
static int occ_clauses[2 * MAXV][MAXC];
static int unassigned_in[MAXC];   /* number of unassigned literals per clause */
static int satisfied[MAXC];       /* recomputed at every propagation step */
static int value[MAXV];           /* -1 unassigned, 0 false, 1 true */
static int assigned[MAXV];        /* trail of assigned variables */
static int trail_len;
static long long decisions;
static long long decision_limit;

static int lit_index(int var, int sign) { return 2 * var + (sign ? 1 : 0); }

static void recompute_satisfied(void) {
    for (int c = 0; c < num_clauses; c++) {
        satisfied[c] = 0;
        for (int j = 0; j < 3; j++) {
            int l = clauses[c][j];
            if (value[l / 2] == l % 2) { satisfied[c] = 1; break; }
        }
    }
}

/* Assign lit = true and update unassigned-literal counters. */
static void assign(int lit) {
    int var = lit / 2, sign = lit % 2;
    value[var] = sign;
    assigned[trail_len++] = var;
    int neg = lit_index(var, !sign);
    for (int i = 0; i < occ_count[neg]; i++) {
        int c = occ_clauses[neg][i];
        unassigned_in[c]--;
    }
}

static void undo_trail(int mark) {
    while (trail_len > mark) {
        int var = assigned[--trail_len];
        int sign = value[var];
        value[var] = -1;
        int neg = lit_index(var, !sign);
        for (int i = 0; i < occ_count[neg]; i++) {
            int c = occ_clauses[neg][i];
            unassigned_in[c]++;
        }
    }
}

/* Unit propagation to fixpoint. Returns 0 on conflict. */
static int propagate_units(void) {
    for (;;) {
        recompute_satisfied();
        int conflict = 0, found = 0;
        for (int c = 0; c < num_clauses && !conflict; c++) {
            if (satisfied[c]) continue;
            if (unassigned_in[c] == 0) { conflict = 1; break; }
            if (unassigned_in[c] != 1) continue;
            /* find the single unassigned literal */
            for (int j = 0; j < 3; j++) {
                int l = clauses[c][j];
                if (value[l / 2] == -1) { assign(l); found = 1; break; }
            }
        }
        if (conflict) return 0;
        if (!found) return 1;
    }
}

static int dpll(void) {
    if (decisions++ > decision_limit) return -1;
    int mark = trail_len;
    if (!propagate_units()) { undo_trail(mark); return 0; }
    recompute_satisfied();
    int all_sat = 1;
    for (int c = 0; c < num_clauses; c++)
        if (!satisfied[c]) { all_sat = 0; break; }
    if (all_sat) { undo_trail(mark); return 1; }
    int best = -1, best_score = -1;
    for (int v = 0; v < MAXV; v++) {
        if (value[v] != -1) continue;
        int score = occ_count[lit_index(v, 0)] + occ_count[lit_index(v, 1)];
        if (score > best_score) { best_score = score; best = v; }
    }
    if (best == -1) { undo_trail(mark); return 0; } /* all assigned, some clause falsified */
    for (int sign = 0; sign < 2; sign++) {
        int mark2 = trail_len;
        assign(lit_index(best, sign));
        int r = dpll();
        undo_trail(mark2);
        if (r != 0) { undo_trail(mark); return r; }
    }
    undo_trail(mark);
    return 0;
}

static void build_occ(void) {
    memset(occ_count, 0, sizeof(occ_count));
    for (int c = 0; c < num_clauses; c++)
        for (int j = 0; j < 3; j++) {
            int l = clauses[c][j];
            occ_clauses[l][occ_count[l]++] = c;
        }
}

static void gen_instance(int n, int m, unsigned seed) {
    rng_state = seed * 2862933555777941757ULL + 3037000493ULL;
    for (int i = 0; i < (int)(rng_below(1000) + 1); i++) rng_next();
    num_clauses = m;
    for (int c = 0; c < m; c++) {
        int used[MAXV];
        memset(used, 0, sizeof(used));
        for (int j = 0; j < 3; j++) {
            int var;
            do { var = rng_below(n); } while (used[var]);
            used[var] = 1;
            clauses[c][j] = lit_index(var, (int)rng_below(2));
        }
    }
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000.0 + ts.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
    int ns[] = {10, 15, 20, 25, 30, 40, 50};
    int instances = 200;
    double ratio = 4.26;
    unsigned seed_base = 20261225u;
    if (argc > 1) instances = atoi(argv[1]);

    decision_limit = 50000000LL;

    FILE *cpu = fopen("/proc/cpuinfo", "r");
    char model[512] = "unknown";
    if (cpu) {
        char line[512];
        while (fgets(line, sizeof line, cpu))
            if (strncmp(line, "model name", 10) == 0) {
                char *p = strchr(line, ':');
                snprintf(model, sizeof model, "%s", p ? p + 2 : line);
                char *nl = strchr(model, '\n'); if (nl) *nl = 0;
                break;
            }
        fclose(cpu);
    }
    time_t now = time(NULL);
    printf("# experiment: dpll_scaling\n");
    printf("# date_utc: %s", asctime(gmtime(&now)));
    printf("# host_cpu: %s\n", model);
    printf("# compiler: gcc -O2 -std=c11\n");
    printf("# solver: DPLL, unit propagation to fixpoint, most-occurrences branching\n");
    printf("# instances_per_n: %d, clause_var_ratio: %.2f\n", instances, ratio);
    printf("# decision_limit: %lld (sat column -1 = limit hit)\n", decision_limit);
    printf("n,ratio,seed,instance,sat,decisions,time_ms\n");

    for (unsigned ni = 0; ni < sizeof ns / sizeof ns[0]; ni++) {
        int n = ns[ni];
        int m = (int)(ratio * n);
        for (int inst = 0; inst < instances; inst++) {
            unsigned seed = seed_base + ni * 1000u + (unsigned)inst;
            gen_instance(n, m, seed);
            build_occ();
            memset(value, -1, sizeof(value));
            for (int c = 0; c < num_clauses; c++) unassigned_in[c] = 3;
            trail_len = 0;
            decisions = 0;
            double t0 = now_ms();
            int r = dpll();
            double t1 = now_ms();
            printf("%d,%.2f,%u,%d,%d,%lld,%.3f\n", n, ratio, seed, inst, r,
                   decisions, t1 - t0);
            fflush(stdout);
        }
    }
    return 0;
}
