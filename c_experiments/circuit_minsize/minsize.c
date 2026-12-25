/*
 * minsize.c — exact minimal circuit sizes for ALL Boolean functions on n = 3
 * inputs (256 functions), computed by breadth-first search over the space of
 * functions, with gate basis {AND, OR, NOT, INPUT, CONST0, CONST1}.
 *
 * Purpose: quantify, for tiny n, the gap between counting-typical functions
 * (the Shannon regime: minimal DNF/circuit size grows like 2^n/n) and the
 * functions that are easy to describe — the empirical counterpart of the
 * formalized diagonal theorem in lean/Pnp/Counting.lean: descriptions are
 * short, but most functions are not among the describable ones at small n
 * either.
 *
 * Method: level-k functions are those computable with exactly k gates
 * (minimum). Level 0 = the 5 basis inputs/constants. Level k+1 functions =
 { f AND g, f OR g, NOT f : f, g from levels <= k, not both at level < k }.
 * A 256-entry array records the first level at which each truth table
 * (8-bit mask over inputs 000..111) appears.
 *
 * Output: CSV: function_id(0..255),tt_bits,min_gates, then a histogram.
 *
 * Build: gcc -O2 -std=c11 -Wall -o minsize minsize.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NFUNCS 256  /* 2^(2^3) = 256 Boolean functions on 3 inputs */

/* truth table for input variable i (i = 0,1,2): bit index = (x2 x1 x0) */
static int tt_input(int i) {
    int tt = 0;
    for (int x = 0; x < 8; x++)
        if ((x >> i) & 1) tt |= 1 << x;
    return tt;
}

static int min_level[NFUNCS];
/* frontier: functions first appearing at the current level */
static int frontier[NFUNCS], frontier_len;
static int next_frontier[NFUNCS], next_len;
static int in_next[NFUNCS];

static void add_next(int tt) {
    if (min_level[tt] != -1) return;      /* already reached earlier */
    if (in_next[tt]) return;
    in_next[tt] = 1;
    next_frontier[next_len++] = tt;
}

int main(void) {
    time_t now = time(NULL);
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

    printf("# experiment: circuit_minsize (exact, exhaustive BFS)\n");
    printf("# date_utc: %s", asctime(gmtime(&now)));
    printf("# host_cpu: %s\n", model);
    printf("# compiler: gcc -O2 -std=c11\n");
    printf("# basis: AND, OR, NOT, INPUT(x0,x1,x2), CONST0, CONST1\n");
    printf("# n = 3 inputs; all %d Boolean functions\n", NFUNCS);
    printf("function_id,tt_binary,tt_decimal,min_gates\n");

    memset(min_level, -1, sizeof(min_level));
    memset(in_next, 0, sizeof(in_next));

    /* level 0: inputs and constants */
    int level0[] = { tt_input(0), tt_input(1), tt_input(2), 0x00, 0xFF };
    int n0 = sizeof level0 / sizeof level0[0];
    for (int i = 0; i < n0; i++) {
        min_level[level0[i]] = 0;
        frontier[frontier_len++] = level0[i];
    }

    int level = 0;
    int all_seen = 0;
    while (!all_seen && level < 64) {
        next_len = 0;
        /* combine everything seen so far (levels <= level) */
        static int seen[NFUNCS];
        int seen_len = 0;
        for (int tt = 0; tt < NFUNCS; tt++)
            if (min_level[tt] != -1 && min_level[tt] <= level)
                seen[seen_len++] = tt;
        for (int i = 0; i < seen_len; i++) {
            int f = seen[i];
            add_next((unsigned char)~f & 0xFF);            /* NOT f */
            for (int j = 0; j < seen_len; j++) {
                int g = seen[j];
                add_next(f & g);                           /* AND */
                add_next(f | g);                           /* OR  */
            }
        }
        /* commit next frontier as level+1 */
        int newly = 0;
        for (int i = 0; i < next_len; i++) {
            int tt = next_frontier[i];
            min_level[tt] = level + 1;
            frontier[frontier_len++] = tt;
            newly++;
        }
        memset(in_next, 0, sizeof(in_next));
        level++;
        all_seen = 1;
        for (int tt = 0; tt < NFUNCS; tt++)
            if (min_level[tt] == -1) { all_seen = 0; break; }
        (void)newly;
    }

    /* per-function dump (function_id = decimal value of the truth table bits
       read as a binary number tt_0..tt_7, a canonical enumeration) */
    for (int tt = 0; tt < NFUNCS; tt++) {
        /* function id: reverse bit order so id's bit k = tt's bit k over input
           k; this makes function_id equal the canonical truth-table string
           read as a binary number over inputs 000,001,...,111 */
        int id = 0;
        for (int x = 0; x < 8; x++)
            if ((tt >> x) & 1) id |= 1 << (7 - x);
        printf("%d,%d,%d,%d\n", id, tt, tt, min_level[tt]);
    }

    /* histogram */
    int hist[64];
    memset(hist, 0, sizeof(hist));
    for (int tt = 0; tt < NFUNCS; tt++)
        if (min_level[tt] >= 0) hist[min_level[tt]]++;
    printf("# histogram: min_gates,count\n");
    for (int l = 0; l < 64; l++)
        if (hist[l] > 0) printf("# %d,%d\n", l, hist[l]);
    return 0;
}
