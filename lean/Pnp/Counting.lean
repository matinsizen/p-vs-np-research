import Pnp.NatExtra

/-!
# Counting: an explicit diagonal theorem for description systems

A *description system* is any partial evaluator `E : List Bool → Option (List Bool)`
mapping a description (a bit-string) to the truth table it denotes. We encode
descriptions by `code_le` (an injection from bit-strings into the naturals via
little-endian binary with a leading `1`), so "descriptions of length ≤ m"
embed into the first `2^(m+1)` indices.

The main theorem `exists_hard_table`: for **every** partial evaluator `E` and
every `m` with `m + 1 ≤ n`, there is a truth table of length `2^n` that `E`
cannot produce from *any* description of length ≤ m. The proof is an explicit
Cantor diagonalization — no choice, no counting — which is precisely why the
argument cannot yield an *explicit* separation witness (see BARRIERS.md).
-/

namespace Pnp

/-- Numeric value of a bit. -/
def bit : Bool → Nat := fun b => match b with | true => 1 | false => 0

/-- Unsigned value of a bit-string, little-endian (first element = LSB). -/
def u_le : List Bool → Nat
  | [] => 0
  | b :: r => bit b + 2 * u_le r

/-- Injection bit-string ↦ Nat: binary value with a leading 1. -/
def code_le (d : List Bool) : Nat := 2 ^ d.length + u_le d

/-- Little-endian bits of `n` down to (and including) its highest set bit,
with the top bit stripped: `decode_le (code_le d) = d`. -/
def decode_le (n : Nat) : List Bool :=
  if n ≤ 1 then [] else decide (n % 2 = 1) :: decode_le (n / 2)

theorem bit_lt (b : Bool) : bit b < 2 := by
  cases b <;> simp [bit] <;> omega

theorem u_le_lt : ∀ d : List Bool, u_le d < 2 ^ d.length := by
  intro d
  induction d with
  | nil => decide
  | cons b r ih =>
    have h2 : 2 ^ (r.length + 1) = 2 ^ r.length * 2 := by rw [Nat.pow_succ]
    have hb := bit_lt b
    simp [u_le, h2, List.length_cons]
    omega

theorem code_le_pos (d : List Bool) : 1 ≤ code_le d :=
  Nat.le_trans (one_le_pow_two d.length) (Nat.le_add_right _ _)

theorem code_le_nil : code_le [] = 1 := rfl

theorem code_le_step (b : Bool) (r : List Bool) :
    code_le (b :: r) = 2 * code_le r + bit b := by
  have h2 : 2 ^ (r.length + 1) = 2 ^ r.length * 2 := by rw [Nat.pow_succ]
  simp [code_le, u_le, h2, List.length_cons]
  omega

theorem code_le_lt (d : List Bool) : code_le d < 2 ^ (d.length + 1) := by
  have h1 : 2 ^ (d.length + 1) = 2 ^ d.length * 2 := by rw [Nat.pow_succ]
  have := u_le_lt d
  simp [code_le, h1]
  omega

theorem decode_le_code : ∀ d : List Bool, decode_le (code_le d) = d := by
  intro d
  induction d with
  | nil => simp [code_le_nil, decode_le]
  | cons b r ih =>
    have hpos : ¬ (2 * code_le r + bit b ≤ 1) := by
      have := code_le_pos r
      have := bit_lt b
      omega
    have hmod : (2 * code_le r + bit b) % 2 = bit b := by
      have := bit_lt b
      omega
    have hdiv : (2 * code_le r + bit b) / 2 = code_le r := by
      have := bit_lt b
      omega
    have hdecide : decide (bit b = 1) = b := by
      cases b <;> simp [bit]
    rw [code_le_step]
    simp only [decode_le, if_neg hpos, hmod, hdiv, hdecide, ih]

/-! ## Explicit truth tables -/

/-- Truth table of a function on indices `0, …, L-1`, in index order. -/
def mkTable (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | L + 1 => mkTable f L ++ [f L]

theorem mkTable_len (f : Nat → Bool) : ∀ L, (mkTable f L).length = L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih => simp [mkTable, ih]

theorem mkTable_getD_lt (f : Nat → Bool) {L i : Nat} (h : i < L) (d : Bool) :
    (mkTable f L).getD i d = f i := by
  have key : ∀ L i, i < L → ∀ d, (mkTable f L).getD i d = f i := by
    intro L
    induction L with
    | zero => intro i h d; simp at h
    | succ L ih =>
      intro i h d
      rw [mkTable]
      have hsplit : i < L ∨ i = L := by omega
      rcases hsplit with h' | he
      · rw [getD_append_lt (by rw [mkTable_len]; omega) d, ih i h' d]
      · subst he
        exact getD_append_mid (by rw [mkTable_len]) d
  exact key L i h d

theorem mkTable_getD_eq (f : Nat → Bool) (L : Nat) (d : Bool) :
    (mkTable f (L + 1)).getD L d = f L := by
  rw [mkTable]
  exact getD_append_mid (by rw [mkTable_len]) d

theorem mkTable_getD_gt (f : Nat → Bool) {L i : Nat} (h : L < i) (d : Bool) :
    (mkTable f (L + 1)).getD i d = d := by
  rw [mkTable]
  exact getD_append_gt (by rw [mkTable_len]; omega) d

/-! ## The diagonal theorem -/

/-- The diagonal bit: index `i` of the hard table refutes the `i`-th description. -/
def hardBit (E : List Bool → Option (List Bool)) (i : Nat) : Bool :=
  match E (decode_le i) with
  | some t => !(t.getD i true)
  | none => true

/-- **Theorem (explicit diagonalization).** For every partial evaluator `E`,
if `m + 1 ≤ n` then some `n`-input truth table is not the value of `E` on any
description of length ≤ `m`. -/
theorem exists_hard_table (E : List Bool → Option (List Bool)) (n m : Nat)
    (hm : m + 1 ≤ n) :
    ∃ t : List Bool, t.length = 2 ^ n ∧ ∀ d, d.length ≤ m → E d ≠ some t := by
  refine ⟨mkTable (hardBit E) (2 ^ n), mkTable_len _ _, ?_⟩
  intro d hd hEd
  have hilt : code_le d < 2 ^ n := by
    have h1 := code_le_lt d
    have h2 : 2 ^ (d.length + 1) ≤ 2 ^ n := two_pow_le_of_le (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  have hdec : decode_le (code_le d) = d := decode_le_code d
  have hget : (mkTable (hardBit E) (2 ^ n)).getD (code_le d) true = hardBit E (code_le d) :=
    mkTable_getD_lt _ hilt true
  have hhard : hardBit E (code_le d) = !(mkTable (hardBit E) (2 ^ n)).getD (code_le d) true := by
    show (match E (decode_le (code_le d)) with
      | some t => !(t.getD (code_le d) true)
      | none => true) = _
    rw [hdec, hEd]
  rw [← hget] at hhard
  cases hb : (mkTable (hardBit E) (2 ^ n)).getD (code_le d) true with
  | true => rw [hb] at hhard; simp at hhard
  | false => rw [hb] at hhard; simp at hhard

end Pnp
