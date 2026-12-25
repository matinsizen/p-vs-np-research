# RESULTS.md — What was proven, disproven, and left open

**Status date: 2026-12-25.** This document is precise about claims. Nothing here overstates.

## 1. Machine-checked theorems (compile in CI, zero `sorry`/`axiom`)

All in [`lean/`](lean/), Lean 4 v4.37.1, **core-only** (no Mathlib; rationale in `METHODOLOGY.md`). Build command: `cd lean && lake build`.

| # | Theorem | File | Statement (informal) |
|---|---|---|---|
| T1 | `p_sub_np` | [`Pnp/PnpDefs.lean`](lean/Pnp/PnpDefs.lean) | For the classes defined in this development (`InP`, `InNP` on a self-contained single-tape TM model), **P ⊆ NP**: a robust polynomial-time decider is an NP verifier that ignores its certificate. |
| T2 | `exists_hard_table` | [`Pnp/Counting.lean`](lean/Pnp/Counting.lean) | **Explicit diagonalization**: for every partial evaluator `E` (description system) and all `m, n` with `m + 1 ≤ n`, some `n`-input truth table is not denoted by any description of length ≤ m. Constructive proof (no choice, no counting). |
| T3 | TapeSim invariance | [`Pnp/Machine.lean`](lean/Pnp/Machine.lean) | Machine execution (`step`, `runN`) is invariant under blank-padding equivalence of configurations (`TapeSim`); accepts/rejects transfer across representations. |
| T4 | Composition simulation | [`Pnp/Reducer.lean`](lean/Pnp/Reducer.lean) | `composeProg F G` simulates `F` step-for-step until `F` halts (`step_compose_simF`, `runN_compose_simF`); wrapper/F/G state families are collision-free by parity construction. |
| T5 | Slide-advance lemmas | [`Pnp/Reducer.lean`](lean/Pnp/Reducer.lean) | `slide_adv_R` / `slide_adv_L`: single-step execution of head-position-`i` configurations over explicit tape contents, for right/left transitions. |

**Faithfulness contract** for the definitions behind T1/T2: [`docs/FAITHFULNESS.md`](docs/FAITHFULNESS.md). Concurrent prior art (Mathlib #35366; Gäher–Kunze Coq mechanization) is credited in [`LITERATURE.md`](LITERATURE.md) §5; no novelty claim over it for P ⊆ NP itself.

## 2. Machine-checked statements of open conjectures (NOT theorems)

In [`lean/Pnp/Conjectures.lean`](lean/Pnp/Conjectures.lean) — `Prop`s only, no `axiom`, no `sorry`: `CookLevinUpper` (SAT ∈ NP), `CookLevinHardness` (every NP language ≤p SAT), `PEqNP`, `PNeNP`, `ConditionalCookLevin` (SAT ∈ P ∧ SAT NP-hard ⟹ P = NP), plus a concrete total 4-bit/literal, 12-bit/clause SAT encoding (`decLit`/`decClause`/`blocks12`/`decodeFormula`). In [`lean/Pnp/Barriers.lean`](lean/Pnp/Barriers.lean): `LargeAt`/`ConstructiveAt`/`NaturalAt`/`UsefulAgainst` and the conditional `NaturalProofsBarrierHypothesis` (Razborov–Rudich skeleton).

## 3. Experimental results (reproducible; raw data committed)

- **`circuit_minsize`** ([`data/circuit_minsize_n3.csv`](data/circuit_minsize_n3.csv)): exact minimal circuit sizes for **all 256** Boolean functions on 3 inputs, basis {AND, OR, NOT, INPUT×3, CONST×2}, by exhaustive BFS. Histogram: level 0 → 5 functions, 1 → 9, 2 → 38, 3 → 114, 4 → 88, 5 → 2. Reading: even at n = 3, the functions describable with ≤ 2 gates are a minority (52/256 ≈ 20%) — the empirical miniature of the diagonal theorem's content.
- **`dpll_scaling`** ([`data/dpll_scaling.csv`](data/dpll_scaling.csv), summary in [`data/dpll_summary.csv`](data/dpll_summary.csv)): 1400 random 3-SAT instances at ratio 4.26, n = 10…50, counter-based DPLL. Mean decisions grow ~n^1.01 in this range (n^1.01 fit on means; max decisions 15 → 467 from n = 10 → 50), SAT fraction drifts 0.81 → 0.57. **This is evidence about this solver at toy scale only** — it is not evidence about worst-case complexity, and we claim no asymptotic conclusion from it.
- Hardware, compiler, flags, and dates are in the CSV headers; SHA-256 checksums in [`data/SHA256SUMS`](data/SHA256SUMS).

## 4. What was attempted and not finished

Transitivity of polynomial-time reductions (`red_trans`), the step that would make `ConditionalCookLevin` provable. The construction and the simulation layer are verified (§1 T4/T5); the remaining subgoals (scan/rewind phase runs and polytime composition) are specified verbatim in [`docs/attic/red_trans_attempt.md`](docs/attic/red_trans_attempt.md). No claim is made about this route's impossibility — see [`BARRIERS.md`](BARRIERS.md) §3.

## 5. Overall claim of this repository

A **(ii) formalized negative result / barrier analysis with new verified infrastructure**: the diagonalization/counting route to P ≠ NP is now *machine-checked* in its formal content and its barrier status is argued precisely (§BARRIERS); the verified definitional core (machine model, P/NP, reductions, composed machines) is reusable; and a reproducible experimental baseline exists for the next, algorithmic-method attempt. P vs NP itself remains open.
