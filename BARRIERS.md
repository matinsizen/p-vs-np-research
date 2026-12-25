# BARRIERS.md — How the known resolution barriers are addressed

Per the mission requirements, before any proof attempt we account for the three known barriers (Baker–Gill–Solovay relativization; Razborov–Rudich natural proofs; Aaronson–Wigderson algebrization). This document is the machine-checked-adjacent version of that accounting, cross-referenced to the Lean files that formalize each claim.

## 1. The approach this repository actually took

The chosen lane (Phase 1 scoring in [`APPROACHES.md`](APPROACHES.md)) is **formalization-first**: build the verified definitional core, prove what is provable, and characterize *why* the classical technique family fails — rather than mounting a direct separation attempt.

## 2. The diagonalization/counting family: what we proved and why it cannot resolve P vs NP

`lean/Pnp/Counting.lean` proves `exists_hard_table`: for **every** partial evaluator `E : List Bool → Option (List Bool)` (i.e., every "description system" that maps bit-strings to the truth tables they denote) and every `m, n` with `m + 1 ≤ n`, there exists a truth table of length `2^n` that is not the value of `E` on any description of length ≤ m. The proof is explicit Cantor diagonalization over the injection `code_le` (little-endian binary with a leading 1); no choice, no counting.

**Why this is exactly the blocked family.** The theorem is *model-independent*: it holds for every `E` simultaneously, including oracle-flavored ones — that is, it **relativizes** in the sense of Baker–Gill–Solovay: nothing in the statement or proof distinguishes ordinary computation from oracle-augmented computation, so it cannot separate P from NP (both sides relativize consistently; BGS 1975 gives oracles with P^A = NP^A and P^B ≠ NP^B). Moreover the hard table it produces is **defined from E** (`hardBit` evaluates `E` on the decoded descriptions) — it is an existentially characterized function *relative to the description system*, not an explicit one. Making it explicit is exactly what the **natural proofs** barrier forbids: a natural property (formalized as `LargeAt ∧ ConstructiveAt` in `lean/Pnp/Barriers.lean`) is constructive and large, and Razborov–Rudich show that under PRG assumptions no such property certifies hardness against P/poly. The diagonal table's "property" (being undescribable by the first `2^n` descriptions) is neither checkable in polynomial time on a *given* table nor usable against P/poly without breaking the very PRGs that make the barrier bite. **Algebrization** (Aaronson–Wigderson) adds no room: the counting/diagonalization argument transfers verbatim to algebraically extended oracles.

**Verdict (honest):** blocked — and now *formalized as such*: the theorem, its non-constructivity (dependence on `E`), and the natural-property statement skeleton are machine-checked; the barrier conclusion itself (`NaturalProofsBarrierHypothesis`) is stated as an unproven `Prop` because a full proof needs a PRG formalization beyond this project's scope.

## 3. The reduction-composition route: attempted, partially verified

Phase 4 attempted the next-strength target: transitivity of polynomial-time reductions (`red_trans`), which combines with a hypothetical mechanized Cook–Levin into the conditional bridge `ConditionalCookLevin` (`lean/Pnp/Conjectures.lean`). What was **verified**:

- `ComputesIn`, `PolyRed` definitions (faithful: delimiter-terminated output, left-edge halt, polytime bound) — `lean/Pnp/Reducer.lean`.
- `composeProg F G`: an explicit composed machine with a parity-based state-space separation (F-states even, wrapper states `10001/10003` odd, G-states `≥ 12001` odd) that provably avoids collisions for arbitrary `F, G`.
- `step_compose_simF` and `runN_compose_simF`: while `F` has not halted, the composed machine simulates `F` step-for-step (proved by induction).

What was **not** completed (the exact remaining subgoals are in [`docs/attic/red_trans_attempt.md`](docs/attic/red_trans_attempt.md)): the scan/rewind phase runs (`slide_adv_R/L` are proved; their iteration over the output region and the polynomial time composition are not). **This is a documented, justified search-space boundary, not a claim of impossibility.** The barrier status of the route itself: a mechanized Cook–Levin would be non-relativizing (it exploits the local structure of computation), so this lane is *not* blocked by BGS or RR — it is simply unfinished here.

## 4. Barrier evasion scorecard (see APPROACHES.md for the full table)

| Candidate | Relativizes? | Natural? | Algebraizes? | Our action |
|---|---|---|---|---|
| Counting/diagonalization | yes | (non-explicit ⇒ moot) | yes | formalized as blocked (`Counting.lean`, `Barriers.lean`) |
| Reduction transitivity + conditional Cook–Levin | no | no | no | partially verified (`Reducer.lean`); assembly documented |
| Williams algorithmic method | no | no | no | recommended next (empirical rehearsal in `c_experiments/dpll_scaling/`) |

## 5. Lessons recorded for the next attempt

1. **A `sorry`-free build proves nothing by itself** — the Arthanari 2026 preprint (`LITERATURE.md` §6) claims a zero-sorry Lean proof of P = NP; faithfulness of the definitions is the real battleground, hence `docs/FAITHFULNESS.md`.
2. The natural-proofs barrier applies to *truth-table-checkable* properties against P/poly; our formalization makes the statement structure precise enough to test future "lower-bound proofs" against mechanically.
3. The most promising verified-viable lane remains Williams' algorithmic method; `data/dpll_scaling.csv` is its empirical rehearsal at toy scale.
