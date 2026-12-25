# METHODOLOGY.md — Reproduction pipeline

Everything here runs on a stock Linux box with `elan` (Lean 4 v4.37.1) and `gcc` ≥ 12. No Mathlib is required (deliberately — see below).

## 1. Lean formalization

```bash
cd lean
lake build          # → "Build completed successfully (N jobs)"
```

- Toolchain pinned in [`lean/lean-toolchain`](lean/lean-toolchain) (`leanprover/lean4:v4.37.1`).
- `autoImplicit` is off (lakefile `leanOptions`), so no accidental free variables.
- CI additionally fails on any `declaration uses 'sorry'` build warning and on any `sorry`/`admit` tactic line (`grep` step in [`ci.yml`](.github/workflows/ci.yml)).
- Module dependency order: `NatExtra` → `Machine` → (`PnpDefs`, `Counting`, `Reducer`) → (`Barriers`, `Conjectures`).

**Why core-only:** the research sandbox's 10 GB disk could not hold Mathlib + oleans + toolchain + data. All arithmetic/list lemmas used by the theorems are hand-proved in [`Pnp/NatExtra.lean`](lean/Pnp/NatExtra.lean) (~190 lines) and the two polymorphic helpers are generic in `α`, so porting to Mathlib would be mechanical.

## 2. C experiments

```bash
make -C c_experiments data     # builds + reruns both experiments into data/
python3 scripts/analyze.py     # rebuilds data/dpll_summary.csv + findings
```

- `dpll_scaling`: 200 random 3-SAT instances per n ∈ {10,15,20,25,30,40,50} at ratio 4.26 (the empirical phase transition), xorshift64* seeded deterministically (`seed_base = 20261225`), decision limit 5·10⁷. Output CSV + header metadata (date, CPU model, compiler flags, solver description).
- `circuit_minsize`: exhaustive BFS over all 256 Boolean functions on n = 3 with basis {AND, OR, NOT, INPUT×3, CONST0, CONST1}; outputs per-function minimum gate counts and a histogram.
- The solver's soundness/completeness notes are in the source header (unit propagation recomputes clause-satisfaction flags at every step — no stale state).

## 3. Data integrity

```bash
sha256sum data/*.csv data/*.txt > data/SHA256SUMS
sha256sum -c data/SHA256SUMS
```

## 4. CI

`.github/workflows/ci.yml` runs on every push: (a) `leanprover/lean-action@v1` builds the Lean tree and a hygiene step fails the build on any `sorry`; (b) `make -C c_experiments test` smoke-runs both experiments.

## 5. Session-specific environment notes

- `ELAN_HOME` and `HOME` were redirected inside the project (`/home/z/my-project/.elan`, `.home`) per sandbox policy; nothing outside the project tree was written.
- GitHub authentication used the token from the uploaded credentials file, sourced at runtime and never echoed, logged, or committed; the remote URL was sanitized after push.
