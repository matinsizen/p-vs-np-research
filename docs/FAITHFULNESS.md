# FAITHFULNESS.md — Interpretive contract of the formalization

A zero-`sorry` build proves nothing unless the definitions mean what they claim. This file states, for each formal object, what it corresponds to classically and where the bridge is not formalized.

## Machine model (`Pnp/Machine.lean`)
Single-tape TM, alphabet {blank, 0, 1, Sep}; configuration `(state, left-list, head-cell, right-list)`; explicit transition function with absorbing accept/reject states. Faithful to the textbook deterministic one-tape model. **Not formalized here:** equivalence with other standard models (multi-tape, RAM, λ-calculus) — classical results, cited in LITERATURE.md §5.

## P (`InP`, robust decidability)
`InP L := ∃ D c k, RobustDecides D L c k` where the decider must decide `L` correctly **both** on the canonical input tape `inputTape x` **and** on every verifier-style tape `inputTape x ++ [Sep] ++ inputTape w` (any `w`). This is *stronger* per-machine than textbook P, and the same class as a language class iff every ordinary decider can be robustified — the standard delimiter-scan-and-wipe construction, which is **not formalized here**. Consequences:
- `p_sub_np` (P ⊆ NP) holds a fortiori for this subclass.
- If robust-P were somehow a proper subclass of standard P, all theorems here remain true (they quantify over the smaller class); the interpretive claim "InP = P" rests on the (standard, unformalized) robustification argument.

## NP (`InNP`)
Standard: polynomial-time verifier on `inputTape x ++ [Sep] ++ inputTape w`, certificates bounded by `(n+1)^j`, time bounded by `c(n+|w|+1)^k`, accepting state absorbing. Faithful.

## Reductions (`PolyRed`, `ComputesIn`)
`f` computed by a machine that halts in its absorbing accept state, head at the left edge, tape content `inputTape (f x) ++ [Sep] ++ replicate d B`, within `c(n+1)^k`. The delimiter makes the output self-delimiting; the left-edge convention is part of the definition (it simplifies composition) and is satisfiable by any output-producing machine that first computes then rewinds — standard, unformalized.

## Counting/diagonalization (`exists_hard_table`)
`E` ranges over **all** partial evaluators (no computability restriction) — the theorem is deliberately maximal: it says even *uncomputable* description systems cannot describe all tables with short descriptions. The barrier reading (non-explicitness) is in BARRIERS.md.

## Conjectures (`Conjectures.lean`)
Statements of open problems as `Prop`s: their logical shape is checked, nothing is proven or assumed. The SAT encoding is a concrete total decoder (4 bits/literal, 12 bits/clause); its polytime decodability is used only interpretively.
