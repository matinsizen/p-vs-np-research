# APPROACHES.md — Phase 1: Candidate Approach Generation and Scoring

Per the mission plan, we enumerate **12 distinct candidate approaches** to resolving P vs NP (or making the strongest defensible partial progress), and score each on three axes:

- **Barrier evasion** (0–3): 3 = plausibly non-relativizing, non-natural, non-algebraizing; 0 = provably blocked by a known barrier.
- **Tractability** (0–3): 3 = an autonomous agent could realistically make verifiable progress in a bounded session; 0 = decades-scale program.
- **Novelty potential** (0–3): 3 = a verified result here would likely be new; 0 = pure re-derivation.

Total possible: 9. Scores are justified judgments based on `LITERATURE.md`, not experimental data.

| # | Approach | Barrier evasion | Tractability | Novelty | Total | Verdict |
|---|---|---|---|---|---|---|
| 1 | Natural-property circuit lower bounds (truth-table properties vs P/poly) | 0 | 1 | 1 | 2 | **BLOCKED** (Razborov–Rudich) |
| 2 | Shannon counting / non-explicit existence of hard functions | 1 | 2 | 1 | 4 | Blocked for separation; formalizable as *negative* result |
| 3 | Diagonalization / time hierarchies | 0 | 2 | 0 | 2 | **BLOCKED** (relativizes, Baker–Gill–Solovay) |
| 4 | Arithmetization / interactive-proof transfer (IP = P#P style) | 1 | 1 | 1 | 3 | **BLOCKED** (algebrizes, Aaronson–Wigderson) |
| 5 | Proof complexity: super-polynomial lower bounds for Frege/extended Frege | 2 | 0 | 2 | 4 | Open subproblem (would imply NP ≠ coNP); decades-scale |
| 6 | Geometric complexity theory (VP vs VNP via representation theory) | 2 | 0 | 2 | 4 | Open; requires permanent-vs-determinant obstructions |
| 7 | Descriptive complexity (separate fixed-point logics capturing P from NP = SO∃) | 1 | 1 | 1 | 3 | Equivalent restatement; no known traction |
| 8 | Karchmer–Wigderson communication complexity / lifting theorems | 2 | 1 | 2 | 5 | Works for monotone/NC¹; gap to general circuits unknown |
| 9 | Williams algorithmic method (faster circuit-SAT ⇒ lower bounds) | 3 | 1 | 2 | 6 | **Best active program**; reaches NEXP ⊄ ACC⁰, not NP yet |
| 10 | Pseudorandomness route: prove PRGs fail ⇒ natural proofs revive | 1 | 1 | 1 | 3 | Conditional and circular-ish; would itself be a crypto breakthrough |
| 11 | Kolmogorov-complexity / resource-bounded measure analyses | 1 | 1 | 1 | 3 | Interesting measure-theoretic restatements; no separation |
| 12 | **Formalization-first**: machine-check the definitional core (P, NP, reductions), proven inclusions, an explicit-diagonal theorem for description systems, and machine-checked barrier scaffolding + reproducible experiments | 3 | 3 | 2 | 8 | **CHOSEN for this project** |

## Rationale for the choice

The mission's no-escape clause requires *verified* deliverables in a bounded run. Approaches 1–4 are provably blocked (0 on barrier evasion) and the honest result they can yield is a formalized account of *why* they are blocked — which is exactly what approach 12 produces. Approaches 5–9 are genuine research programs but their next step is measured in person-years, not agent-sessions; for these we document the precise gap instead of pretending.

Approach 12 is chosen because:

1. **It yields theorems that compile.** `P ⊆ NP`, closure of P under complement, transitivity of polynomial-time reductions, and an explicit Cantor-style diagonal theorem ("for every description evaluator there is an n-input truth table not describable by any of the first 2^n descriptions") are all provable, faithful, and — for the diagonal theorem in this exact form — not previously formalized in Lean 4 to our knowledge (prior art checked: `LITERATURE.md` §5).
2. **It hardens the barrier discussion.** The diagonal theorem exhibits the *exact* point where the counting/diagonalization family stops: it produces an existentially quantified hard function, and any attempt to make it constructive re-introduces the natural-proofs trap. `BARRIERS.md` and `Pnp/Barriers.lean` encode this.
3. **It feeds the attack loop.** Attempting the next-strength theorem (Cook–Levin formalization) and capturing the precise failing subgoals (`docs/attic/`) is itself the documented, reproducible negative result the mission accepts as a deliverable.

## Explicitly considered and rejected for this run

- **Re-proving Cook–Levin in Lean 4 from scratch**: prior art exists in Coq (Gäher–Kunze) and a Mathlib proposal is open (#35366); a full re-proof is a multi-week formalization project on its own. We state it as a faithful conjecture instead and document the attack in Phase 4.
- **Claiming any P vs NP resolution**: every such claim found in the survey (§6 of `LITERATURE.md`) either failed community scrutiny or is unverified. We do not make one.

## Recommended next attack for a future session

Approach 9 (Williams' algorithmic method) is the only scored approach with barrier evasion 3 and an active, incremental path: design a slightly-faster-than-brute-force algorithm for a restricted Circuit-SAT and lift it to a lower bound. The C experiments in `c_experiments/dpll_scaling/` are a small-scale empirical rehearsal of the first half of that loop (algorithmic progress on SAT instances), included so a future session can measure where the brute-force frontier actually sits.
