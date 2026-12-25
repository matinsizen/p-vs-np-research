/-!
# NatExtra: auxiliary Nat/List lemmas proved from scratch (no Mathlib)

Elementary facts about `Nat` powers and monotonicity, plus small `List.getD`
utilities, used by the rest of the development. Everything is proved by
structural induction or `omega`.
-/

namespace Pnp

/-! ## Multiplication monotonicity -/

theorem mul_le_mul_right_of_le {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => omega
  | succ c ih => simp only [Nat.mul_succ] at ih ⊢; omega

theorem mul_le_mul_left_of_le {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  have := mul_le_mul_right_of_le h c
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at this
  exact this

theorem mul_le_mul_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (mul_le_mul_left_of_le h2 a) (mul_le_mul_right_of_le h1 d)

/-! ## Power monotonicity -/

theorem pow_le_pow_left_of_le {a b : Nat} (h : a ≤ b) : ∀ k, a ^ k ≤ b ^ k := by
  intro k
  induction k with
  | zero => simp [Nat.pow_zero]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact mul_le_mul_of_le ih h

theorem one_le_pow {a : Nat} (ha : 1 ≤ a) : ∀ k, 1 ≤ a ^ k := by
  intro k
  induction k with
  | zero => simp [Nat.pow_zero]
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : a ^ k * 1 ≤ a ^ k * a := mul_le_mul_left_of_le ha _
    rw [Nat.mul_one] at h1
    exact Nat.le_trans ih h1

theorem one_le_pow_two (n : Nat) : 1 ≤ 2 ^ n := one_le_pow (by omega) n

theorem pow_le_pow_right_of_ge_one {a : Nat} (ha : 1 ≤ a) : ∀ e b, b ≤ e → a ^ b ≤ a ^ e := by
  intro e
  induction e with
  | zero =>
    intro b h
    have hb : b = 0 := by omega
    subst hb
    simp [Nat.pow_zero]
  | succ e ih =>
    intro b h
    cases Nat.eq_zero_or_pos b with
    | inl hb =>
      subst hb
      simp [Nat.pow_zero]
      exact one_le_pow ha (e + 1)
    | inr hb =>
      have h1 : b - 1 ≤ e := by omega
      have h2 := ih (b - 1) h1
      have hb1 : b = b - 1 + 1 := by omega
      rw [hb1, Nat.pow_succ, Nat.pow_succ]
      exact mul_le_mul_right_of_le h2 a

theorem two_pow_le_of_le {m n : Nat} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n :=
  pow_le_pow_right_of_ge_one (by omega) n m h

/-! ## `a ≤ a ^ k` for `k ≥ 1` (absorbs linear terms into polynomial bounds) -/

theorem pow_ge_base_of_ge_one {a : Nat} (ha : 1 ≤ a) : ∀ k, 1 ≤ k → a ≤ a ^ k := by
  intro k hk
  match k, hk with
  | 0, hk => omega
  | 1, _ => rw [Nat.pow_one]; exact Nat.le_refl a
  | k + 2, _ =>
    rw [Nat.pow_succ]
    have h1 : a ≤ a ^ (k + 1) := pow_ge_base_of_ge_one ha (k + 1) (by omega)
    have h2 : a ^ (k + 1) * 1 ≤ a ^ (k + 1) * a := mul_le_mul_left_of_le ha _
    rw [Nat.mul_one] at h2
    exact Nat.le_trans h1 h2

/-! ## `List.getD` over `l ++ [a]` -/

theorem getD_append_lt {l : List Bool} {a : Bool} {i : Nat} (h : i < l.length) (d : Bool) :
    (l ++ [a]).getD i d = l.getD i d := by
  have key : ∀ (l : List Bool) (i : Nat), i < l.length → ∀ d, (l ++ [a]).getD i d = l.getD i d := by
    intro l
    induction l with
    | nil => intro i h d; simp at h
    | cons b l' ih =>
      intro i h d
      cases i with
      | zero => rfl
      | succ i =>
        have h' : i < l'.length := by simp only [List.length_cons] at h; omega
        exact ih i h' d
  exact key l i h d

theorem getD_append_mid {l : List Bool} {a : Bool} {i : Nat} (h : l.length = i) (d : Bool) :
    (l ++ [a]).getD i d = a := by
  have key : ∀ (l : List Bool) (i : Nat), l.length = i → ∀ d, (l ++ [a]).getD i d = a := by
    intro l
    induction l with
    | nil => intro i h d; subst h; rfl
    | cons b l' ih =>
      intro i h d
      cases i with
      | zero => simp only [List.length_cons] at h; omega
      | succ i =>
        have h' : l'.length = i := by simp only [List.length_cons] at h; omega
        exact ih i h' d
  exact key l i h d

theorem getD_append_gt {l : List Bool} {a : Bool} {i : Nat} (h : l.length < i) (d : Bool) :
    (l ++ [a]).getD i d = d := by
  have key : ∀ (l : List Bool) (i : Nat), l.length < i → ∀ d, (l ++ [a]).getD i d = d := by
    intro l
    induction l with
    | nil =>
      intro i h d
      cases i with
      | zero => simp only [List.length_nil] at h; omega
      | succ i => rfl
    | cons b l' ih =>
      intro i h d
      cases i with
      | zero => simp only [List.length_cons] at h; omega
      | succ i =>
        have h' : l'.length < i := by simp only [List.length_cons] at h; omega
        exact ih i h' d
  exact key l i h d

theorem dropLast_append_last {l : List Bool} {b : Bool} : (l ++ [b]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons a l' ih => simp [List.dropLast, ih]

theorem rev_take_succ {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) :
    (l.take (i + 1)).reverse = l.getD i d :: (l.take i).reverse := by
  have key : ∀ (l : List α) (i : Nat), i < l.length → ∀ d,
      (l.take (i + 1)).reverse = l.getD i d :: (l.take i).reverse := by
    intro l
    induction l with
    | nil => intro i h d; simp at h
    | cons a l' ih =>
      intro i h d
      cases i with
      | zero =>
        have e1 : (a :: l').take 1 = a :: ([] : List α) := rfl
        have e2 : (a :: l').getD 0 d = a := rfl
        rw [e1, e2]
        rfl
      | succ i =>
        have h' : i < l'.length := by simp only [List.length_cons] at h; omega
        have e1 : (a :: l').take (i + 2) = a :: (l'.take (i + 1)) := rfl
        have e2 : (a :: l').take (i + 1) = a :: (l'.take i) := rfl
        have e3 : (a :: l').getD (i + 1) d = l'.getD i d := rfl
        rw [e1, e2, e3, List.reverse_cons, List.reverse_cons, ih i h' d, List.cons_append]
  exact key l i h d

theorem rev_take_all {l : List Bool} :
    (l.take l.length).reverse = l.reverse := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    have e : (a :: l').take (a :: l').length = a :: (l'.take l'.length) := rfl
    rw [e, List.reverse_cons, ih, List.reverse_cons]

theorem drop_cons_getD {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) :
    l.drop i = l.getD i d :: l.drop (i + 1) := by
  have key : ∀ (l : List α) (i : Nat), i < l.length →
      l.drop i = l.getD i d :: l.drop (i + 1) := by
    intro l
    induction l with
    | nil => intro i h; simp at h
    | cons a l' ih =>
      intro i h
      cases i with
      | zero => rfl
      | succ i =>
        have h' : i < l'.length := by simp only [List.length_cons] at h; omega
        show l'.drop i = l'.getD i d :: l'.drop (i + 1)
        exact ih i h'
  exact key l i h

end Pnp
