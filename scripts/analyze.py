#!/usr/bin/env python3
"""Summarize the dpll_scaling and circuit_minsize experiment data.

Writes data/dpll_summary.csv (per-n statistics) and prints the key findings
block used in RESULTS.md. Pure-stdlib, deterministic.
"""
import csv, math, statistics, os

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")

def main():
    rows = []
    with open(os.path.join(DATA, "dpll_scaling.csv")) as f:
        for line in f:
            if line.startswith("#") or line.startswith("n,"):
                continue
            n, ratio, seed, inst, sat, dec, ms = line.strip().split(",")
            rows.append(dict(n=int(n), sat=int(sat), dec=int(dec), ms=float(ms)))

    summary = {}
    for r in rows:
        summary.setdefault(r["n"], []).append(r)

    out_path = os.path.join(DATA, "dpll_summary.csv")
    with open(out_path, "w") as f:
        f.write("n,instances,sat_frac,unsat_frac,timeout_frac,"
                "mean_decisions,median_decisions,max_decisions,mean_ms\n")
        for n in sorted(summary):
            rs = summary[n]
            sat = sum(1 for r in rs if r["sat"] == 1)
            unsat = sum(1 for r in rs if r["sat"] == 0)
            to = sum(1 for r in rs if r["sat"] == -1)
            non_to = [r["dec"] for r in rs if r["sat"] != -1]
            mean = statistics.mean(non_to) if non_to else float("nan")
            med = statistics.median(non_to) if non_to else float("nan")
            mx = max(non_to) if non_to else float("nan")
            ms_mean = statistics.mean([r['ms'] for r in rs])
            f.write(f"{n},{len(rs)},{sat/len(rs):.3f},{unsat/len(rs):.3f},"
                    f"{to/len(rs):.3f},{mean:.1f},{med:.1f},{mx},{ms_mean:.3f}\n")

    print("== dpll_scaling summary (see data/dpll_summary.csv) ==")
    for n in sorted(summary):
        rs = summary[n]
        non_to = [r["dec"] for r in rs if r["sat"] != -1]
        sat = sum(1 for r in rs if r["sat"] == 1)
        print(f"n={n:3d}: sat {sat/len(rs):.2f}, mean decisions "
              f"{statistics.mean(non_to):9.1f}, max {max(non_to)}")

    # exponential-growth fit on mean decisions vs n (data points n >= 10)
    pts = [(n, statistics.mean([r["dec"] for r in summary[n] if r["sat"] != -1]))
           for n in sorted(summary)]
    xs = [math.log(n) for n, _ in pts]
    ys = [math.log(d) for _, d in pts]
    k = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs)
    print(f"== power-law fit: mean decisions ~ n^{k:.2f} ==")

    print("\n== circuit_minsize n=3 histogram (basis AND/OR/NOT/INPUT/CONST) ==")
    hist = {}
    with open(os.path.join(DATA, "circuit_minsize_n3.csv")) as f:
        for line in f:
            if line.startswith("#"):
                continue
            if not line[:1].isdigit():
                continue
            parts = line.strip().split(",")
            if len(parts) == 4:
                g = int(parts[3])
                hist[g] = hist.get(g, 0) + 1
    for g in sorted(hist):
        print(f"min_gates={g}: {hist[g]} functions ({100*hist[g]/256:.1f}%)")
    total = sum(hist.values())
    print(f"total functions: {total} (expect 256)")

if __name__ == "__main__":
    main()
