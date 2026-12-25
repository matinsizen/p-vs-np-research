# p-vs-np-research

**An autonomous, machine-checked research attempt on P vs NP: formalized complexity theory in Lean 4, reproducible C experiments, and a precise account of why the known resolution barriers block this route.**

## Plain-English summary (3 sentences)

We built a from-scratch, fully machine-checked formalization of computational complexity in Lean 4 — a single-tape Turing machine model, the classes P and NP, polynomial-time reductions, a proof of **P ⊆ NP**, and an explicit Cantor-style **diagonalization theorem** showing that for *every* description system there is a truth table that no short description denotes. We ran reproducible C experiments (exact minimal circuit sizes for all 256 three-input Boolean functions, and DPLL search-cost scaling on random 3-SAT) that numerically cross-check the formal picture: describable functions are rare, and search cost explodes with instance size. We did **not** resolve P vs NP — we prove in `BARRIERS.md` that the diagonalization/counting family our Lean theorems formalize is precisely the family the natural-proofs barrier (Razborov–Rudich) blocks, and we document the exact remaining subgoals for the next step (transitivity of reductions → the conditional Cook–Levin bridge).

## Result status

This repository is a **(ii) formalized negative result / barrier analysis with new verified infrastructure**:

- ✅ **Verified theorems** (`lean/Pnp/`): `p_sub_np` (P ⊆ NP), `exists_hard_table` (explicit diagonalization for description systems), TapeSim invariance of execution, composition/simulation machinery for `composeProg`. CI runs `lake build` on every push; the build fails on any `sorry`/`admit`.
- ✅ **Reproducible experiments** (`c_experiments/`): exact, exhaustive BFS minimum circuit sizes for all 256 functions on 3 inputs; DPLL scaling sweep over 1400 random 3-SAT instances (n = 10…50 at ratio 4.26). Raw CSVs + checksums in `data/`.
- ❌ **Not claimed**: any resolution of P vs NP, any new separation, any lower bound for an NP-complete problem. See "What this does NOT claim".

## Badges

| | |
|---|---|
| Lean build + CI | ![CI](https://github.com/matinsizen/p-vs-np-research/actions/workflows/ci.yml/badge.svg) |
| License | ![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg) |
| Formalization | ![Lean 4](https://img.shields.io/badge/Lean%204-v4.37.1-purple) |
| DOI (Zenodo) | ![DOI pending](https://img.shields.io/badge/DOI-Zenodo%20deposit%20pending-orange) |

(The Zenodo deposit requires an account credential that was not available in the research sandbox; `CITATION.cff` is provided and ready. This is recorded in `LOG.md`.)

## Keywords / what this repo is about

P vs NP, polynomial time, NP-complete, Lean 4 formalization, circuit lower
bound, natural proofs barrier, relativization, algebrization, Turing machine
formalization, reproducible computational complexity, DPLL, phase transition,
description complexity, diagonalization.

## What this does NOT claim

1. **No resolution of P vs NP** is claimed, in either direction. Every claimed resolution surveyed in `LITERATURE.md` §6 failed scrutiny or is unverified; we add none.
2. **No new lower bound** for any NP-complete problem is claimed.
3. The `InP` class defined here is *robust*-decider P (deciders must be correct on the canonical input tape **and** on all verifier-style tapes `inputTape x ++ [Sep] ++ inputTape w`). The `P ⊆ NP` theorem is valid a fortiori for this subclass. The bridge "every ordinary decider can be robustified" (delimiter-scan-and-wipe) is standard but **not formalized here** — see `docs/FAITHFULNESS.md`.
4. `CookLevinUpper`/`CookLevinHardness`/`PEqNP`/`PNeNP`/`ConditionalCookLevin` are **machine-checked statements of open conjectures**, not theorems — no `axiom`, no `sorry`, and no proof is claimed.

## Repository layout

| Path | Contents |
|---|---|
| [`lean/`](lean/) | Lean 4 (v4.37.1, **core-only — no Mathlib**) formalization |
| [`lean/Pnp/Machine.lean`](lean/Pnp/Machine.lean) | Single-tape TM model, `TapeSim` blank-padding invariance |
| [`lean/Pnp/PnpDefs.lean`](lean/Pnp/PnpDefs.lean) | `InP`/`InNP`/robust decidability, **`p_sub_np`** |
| [`lean/Pnp/Counting.lean`](lean/Pnp/Counting.lean) | **`exists_hard_table`** — explicit diagonalization theorem |
| [`lean/Pnp/Reducer.lean`](lean/Pnp/Reducer.lean) | `PolyRed`, `ComputesIn`, `composeProg`, simulation lemmas |
| [`lean/Pnp/Barriers.lean`](lean/Pnp/Barriers.lean) | Natural-property (Razborov–Rudich) scaffolding |
| [`lean/Pnp/Conjectures.lean`](lean/Pnp/Conjectures.lean) | SAT encoding + open conjectures as checked `Prop`s |
| [`c_experiments/`](c_experiments/) | `dpll_scaling/`, `circuit_minsize/`, Makefile |
| [`data/`](data/) | Raw CSVs, summaries, SHA-256 checksums |
| [`scripts/`](scripts/) | Orchestration + analysis |
| [`docs/`](docs/) | `FAITHFULNESS.md`, `attic/` (failed attempts, verbatim) |
| [`BARRIERS.md`](BARRIERS.md) | Relativization / natural proofs / algebrization analysis |
| [`RESULTS.md`](RESULTS.md) | Precise statement of what was and was not established |
| [`LITERATURE.md`](LITERATURE.md) | Surveyed prior work with links (Phase 0) |
| [`APPROACHES.md`](APPROACHES.md) | 12 scored candidate approaches (Phase 1) |
| [`METHODOLOGY.md`](METHODOLOGY.md) | Reproduction pipeline |
| [`LOG.md`](LOG.md) | Chronological research diary |

## How to reproduce

### Lean (theorems)

```bash
# requires elan (https://leanprover.github.io/lean4/)
cd lean
lake build          # builds all modules; fails on any sorry/admit
```

Expected: `Build completed successfully`. CI runs exactly this on every push.

### C experiments

```bash
make -C c_experiments data      # builds and reruns both experiments into data/
python3 scripts/analyze.py      # regenerates data/dpll_summary.csv + findings
```

Hardware and flags are recorded in the CSV headers; the committed CSVs were produced on the sandbox host recorded in `LOG.md`.

## FAQ

**Did you solve P vs NP?** No. See "What this does NOT claim" and `BARRIERS.md`.

**Then what is here that is new?** A self-contained Lean 4 formalization (core-only, no Mathlib) of a faithful single-tape TM model with P/NP/reductions, a proven `P ⊆ NP`, an *explicit* diagonalization theorem for arbitrary description systems with its barrier interpretation, plus reproducible experiments that cross-check the formal story numerically. Concurrent prior art is credited in `LITERATURE.md` §5 — notably Mathlib PR discussion #35366 (P/NP on `TM1`, still open) and the Gäher–Kunze Coq Cook–Levin mechanization; no novelty is claimed over them for P ⊆ NP itself.

**Why no Mathlib?** The research sandbox has a 10 GB disk; Mathlib + cached oleans did not fit alongside the toolchain and experiment data. Everything needed was proved from scratch in `Pnp/NatExtra.lean` (~180 lines). CI therefore builds in minutes, without Mathlib cache.

**Why should the experiments matter if the theorems are the point?** The mission requires computational evidence to be traceable and reproducible; the two experiments cross-check the formal claims' empirical content (describability is rare; search cost explodes) and give the next session a measured starting point for the Williams-style algorithmic route.

**What would the next session do first?** Finish `red_trans` (transitivity of `PolyRed`) from the exact subgoals in `docs/attic/red_trans_attempt.md`, then the conditional Cook–Levin bridge, then attack the Williams algorithmic program (see `APPROACHES.md`).

## License

MIT — see [`LICENSE`](LICENSE).
