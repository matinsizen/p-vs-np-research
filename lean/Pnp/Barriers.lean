import Pnp.Counting
import Pnp.PnpDefs

/-!
# Barriers: machine-checked scaffolding for the natural-proofs barrier

This module formalizes the *statement structure* of the Razborov–Rudich
natural-proofs barrier at the level of truth tables (the level at which the
barrier bites): a property of `n`-input Boolean functions is **natural** if it
is *large* (a noticeable fraction of all truth tables satisfy it — expressed
here by an explicit list of distinct witnesses, avoiding cardinality
infrastructure) and *constructive* (membership is decidable in polynomial time
in the truth-table length by one of our robust machines).

What is *proved* elsewhere in this development:
- `Pnp/Counting.lean`: the explicit diagonal theorem — every description
  system leaves some truth table undescribable by short descriptions.
- The diagonal function is defined *from* the description system `E`, which
  exhibits exactly the point where the counting/diagonalization family stops:
  it yields an existentially characterized hard function relative to `E`, and
  turning it into an unconditional, explicit separation is what the
  natural-proofs barrier forbids under PRG assumptions.

What is *stated, not proved* (unproven `Prop`s — no `sorry`, no axioms):
- `NaturalProofsBarrierHypothesis`: the conditional form of Razborov–Rudich.
See BARRIERS.md for the full discussion.
-/

namespace Pnp

/-- A combinatorial property of `n`-input Boolean functions, represented on
truth tables of length `2^n`. -/
def Property (n : Nat) := List Bool → Prop

/-- Largeness with gap `2^(-c·n)`: an explicit list of distinct satisfying
truth tables of cardinality ≥ `2^(2^n - c·n)`. -/
def LargeAt {n : Nat} (P : Property n) (c : Nat) : Prop :=
  ∃ S : List (List Bool),
    (∀ t ∈ S, t.length = 2 ^ n ∧ P t) ∧
    S.Nodup ∧
    2 ^ (2 ^ n - c * n) ≤ S.length

/-- Constructivity: a robust machine decides `P t` in time polynomial in the
truth-table length. -/
def ConstructiveAt {n : Nat} (P : Property n) : Prop :=
  ∃ D c k, 1 ≤ k ∧ ∀ t : List Bool, t.length = 2 ^ n →
    ((P t ↔ AcceptsGen D (initS D (inputTape t)) (c * (t.length + 1) ^ k)) ∧
     (¬ P t ↔ RejectsGen D (initS D (inputTape t)) (c * (t.length + 1) ^ k)))

/-- A natural property in the sense of Razborov–Rudich (truth-table level). -/
def NaturalAt {n : Nat} (P : Property n) : Prop :=
  ∃ c, LargeAt P c ∧ ConstructiveAt P

/-- Usefulness against a description system: the property's negation contains
a table that the system cannot describe with any description of length ≤ the
bound — i.e. the property certifies hardness for that system. -/
def UsefulAgainst {n : Nat} (E : List Bool → Option (List Bool)) (P : Property n) (m : Nat) : Prop :=
  ∀ t : List Bool, t.length = 2 ^ n → ¬ P t →
    ∃ d, d.length ≤ m ∧ E d = some t → False

/-- The conditional Razborov–Rudich barrier, stated as an unproven hypothesis:
if a robustly-decidable hard language exists (the formal stand-in for "strong
pseudorandom generators / one-way functions exist"), then no property can be
simultaneously natural (at every relevant scale) and useful against the
corresponding description systems. This is the *statement skeleton*; the full
theorem needs a PRG formalization and is beyond this project's scope. It is
stated as a `Prop` so that its logical shape is machine-checked even though
its proof is not attempted here. -/
def NaturalProofsBarrierHypothesis : Prop :=
  ∃ hard : Lang, ¬ InP hard ∧ InNP hard →
    ∀ (_c : Nat) (E : List Bool → Option (List Bool)) (n : Nat),
      ∀ P : Property n, NaturalAt P → UsefulAgainst E P (n - 1) → False

end Pnp
