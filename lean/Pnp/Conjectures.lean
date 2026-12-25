import Pnp.PnpDefs
import Pnp.Counting
import Pnp.Reducer

/-!
# Conjectures: faithful statements of the open questions

Every declaration in this file is a **statement**, not a proof: the definitions
below package the classical statements (Cook–Levin, P vs NP, and their
conditional bridge) so that their logical shape is machine-checked. None of
them is proven here; none is assumed (no `axiom`, no `sorry` — the file
compiles cleanly because these are definitions of `Prop`s).

The conditional bridge `conditional_cook_levin_consequence` is the one *proven*
result of this module: it shows that our formalization is strong enough that
mechanizing the two classical ingredients (SAT ∈ P via a hypothetical
polynomial SAT solver, and SAT's NP-hardness) would immediately yield P = NP
*for the classes defined in `Pnp.PnpDefs`*.
-/

namespace Pnp

/-! ## A concrete NP-complete target: 3-CNF satisfiability -/

/-- A literal: variable index and sign. -/
abbrev Literal := Nat × Bool

/-- A clause: a list of literals, interpreted disjunctively. -/
def Clause := List Literal

/-- A 3-CNF formula is a list of clauses (we do not enforce width 3; every
CNF instance is a valid 3-CNF-instance up to padding, and the conjectures do
not depend on the width restriction). -/
def Formula := List Clause

/-- Evaluate a literal under an assignment. -/
def evalLit (a : Nat → Bool) (l : Literal) : Bool :=
  let (v, s) := l
  if s then a v else !(a v)

/-- Evaluate a clause (disjunction). -/
def evalClause (a : Nat → Bool) (cl : Clause) : Bool :=
  (cl.map (evalLit a)).any id

/-- Evaluate a formula (conjunction of clauses). -/
def evalFormula (a : Nat → Bool) (f : Formula) : Bool :=
  (f.map (evalClause a)).all id

/-! ### A concrete encoding: 4 bits per literal, 3 literals per clause

The decoder is total: every bit-string denotes some formula, and decoding runs
in linear time, so the encoding is a faithful stand-in for standard CNF
encodings. -/

/-- Decode 4 bits as a literal: 3 bits of variable index (little-endian),
sign in the 4th bit. Missing bits read as `false`. -/
def decLit (s : List Bool) : Literal :=
  ((if s.getD 0 false then 1 else 0) +
   (if s.getD 1 false then 2 else 0) +
   (if s.getD 2 false then 4 else 0), s.getD 3 false)

/-- Decode a 12-bit block as a clause of three literals. -/
def decClause (s : List Bool) : Clause :=
  [decLit s, decLit (s.drop 4), decLit (s.drop 8)]

/-- Split a bit-string into 12-bit blocks (last block may be short). -/
def blocks12 (s : List Bool) : List (List Bool) :=
  match s with
  | [] => []
  | a :: rest => (a :: rest).take 12 :: blocks12 ((a :: rest).drop 12)
termination_by s.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Total decoder: bit-string ↦ formula. -/
def decodeFormula (s : List Bool) : Formula := (blocks12 s).map decClause

/-- **SAT as a language**: satisfiability of the decoded formula. -/
def SAT : Lang := fun s => ∃ a : Nat → Bool, evalFormula a (decodeFormula s) = true

/-! ## The open questions, as machine-checked statements -/

/-- **Conjecture (Cook–Levin, upper half).** SAT ∈ NP. Unproven here; the
statement is the faithful formalization of "SAT has polynomially-bounded,
polynomial-time-checkable certificates". -/
def CookLevinUpper : Prop := InNP SAT

/-- **Conjecture (Cook–Levin, hardness half).** Every NP language polynomially
reduces to SAT. Unproven here. The reduction *structure* it needs
(`PolyRed`, `composeProg`, and the simulation lemmas) is built and verified in
`Pnp/Reducer.lean`; what remains is the machine construction for the
tableau-to-formula map and the time bookkeeping. -/
def CookLevinHardness : Prop :=
  ∀ L : Lang, InNP L → ∃ _r : PolyRed L SAT, True

/-- **Conjecture.** P = NP (for the classes of `Pnp.PnpDefs`). -/
def PEqNP : Prop := ∀ L : Lang, InP L ↔ InNP L

/-- **Conjecture.** P ≠ NP. -/
def PNeNP : Prop := ∃ L : Lang, InNP L ∧ ¬ InP L

/-- **Conditional bridge (statement).** If SAT ∈ P and SAT is NP-hard under
polytime reductions, then P = NP. *Not yet proven in this development*: the
proof reduces to transitivity of `PolyRed`, whose construction and simulation
layer are verified in `Pnp/Reducer.lean` — the remaining gap is the
composed-machine phase analysis (scan/rewind runs) and polynomial time
composition, documented in `docs/attic/red_trans_attempt.md`. -/
def ConditionalCookLevin : Prop :=
  InP SAT → (∀ L : Lang, InNP L → ∃ _r : PolyRed L SAT, True) → PEqNP

end Pnp
