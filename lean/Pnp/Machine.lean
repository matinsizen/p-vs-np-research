/-!
# Machine: a faithful single-tape Turing machine model

Alphabet: `B` (blank), `S0`/`S1` (input bits), `Sep` (separator between input
and certificate / output delimiter). A configuration is `(state, left-list,
head-cell, right-list)` where `tl` lists the cells left of the head (nearest
first) and `tr` the cells right of the head (nearest first). A program is an
explicit transition function plus distinguished start/accept/reject states.

Accepting and rejecting states are absorbing in `step`, so `runN` (fuel-based
execution) stabilizes once the machine has decided.
-/

namespace Pnp

inductive Sym | B | S0 | S1 | Sep

inductive Dir | L | R

structure Cfg where
  st : Nat
  tl : List Sym
  hd : Sym
  tr : List Sym

structure Prog where
  trans : Nat → Sym → Option (Nat × Sym × Dir)
  start : Nat
  acc : Nat
  rej : Nat
  hne : acc ≠ rej

/-- Full tape content as a finite list (head cell included). -/
def contentOf (c : Cfg) : List Sym := c.tl.reverse ++ c.hd :: c.tr

def step (p : Prog) (c : Cfg) : Cfg :=
  if c.st = p.acc ∨ c.st = p.rej then c else
    match p.trans c.st c.hd with
    | none => c
    | some (s, b, d) =>
      match d with
      | Dir.L => match c.tl with
        | [] => ⟨s, [], .B, b :: c.tr⟩
        | a :: l => ⟨s, l, a, b :: c.tr⟩
      | Dir.R => match c.tr with
        | [] => ⟨s, b :: c.tl, .B, []⟩
        | a :: r => ⟨s, b :: c.tl, a, r⟩

def runN (p : Prog) (c : Cfg) : Nat → Cfg
  | 0 => c
  | k + 1 => runN p (step p c) k

theorem runN_add (p : Prog) (c : Cfg) : ∀ a b, runN p c (a + b) = runN p (runN p c a) b := by
  intro a
  induction a generalizing c with
  | zero => intro b; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b
    have hab : a + 1 + b = a + b + 1 := by omega
    rw [hab]
    show runN p (step p c) (a + b) = runN p (runN p c (a + 1)) b
    rw [ih (step p c) b]
    rfl

/-! ## Accept / reject predicates -/

def AcceptsGen (p : Prog) (c : Cfg) (t : Nat) : Prop := (runN p c t).st = p.acc
def RejectsGen (p : Prog) (c : Cfg) (t : Nat) : Prop := (runN p c t).st = p.rej

/-! ## Input encoding -/

def bitSym : Bool → Sym := fun b => match b with | true => .S1 | false => .S0

def inputTape (x : List Bool) : List Sym := x.map bitSym

def encIn (x w : List Bool) : List Sym := inputTape x ++ [Sym.Sep] ++ inputTape w

def initS (p : Prog) (s : List Sym) : Cfg :=
  match s with
  | [] => ⟨p.start, [], .B, []⟩
  | a :: l => ⟨p.start, [], a, l⟩

def initP (p : Prog) (x : List Bool) : Cfg := initS p (inputTape x)

/-! ## Length bounds -/

theorem step_len (p : Prog) (c : Cfg) :
    (contentOf (step p c)).length ≤ (contentOf c).length + 1 := by
  unfold step contentOf
  split
  · simp
  · rename_i hab
    cases ht : p.trans c.st c.hd with
    | none => simp
    | some t =>
      obtain ⟨s, b, d⟩ := t
      cases d with
      | L =>
        cases c.tl with
        | nil => simp
        | cons a l => simp
      | R =>
        cases c.tr with
        | nil => simp
        | cons a r => simp

theorem runN_len (p : Prog) (c : Cfg) :
    ∀ k, (contentOf (runN p c k)).length ≤ (contentOf c).length + k := by
  intro k
  induction k generalizing c with
  | zero => simp [runN]
  | succ k ih =>
    show (contentOf (runN p (step p c) k)).length ≤ (contentOf c).length + (k + 1)
    have ih' := ih (step p c)
    have h1 := step_len p c
    have h2 : (contentOf (step p c)).length + k ≤ (contentOf c).length + (k + 1) := by omega
    exact Nat.le_trans ih' h2

/-! ## Blank-padding equivalence of configurations

`TapeSim c c'` says `c` and `c'` describe the same physical tape: same state,
same head cell, and the lists differ only by blank cells at the far ends
(implicit blanks made explicit). Execution is invariant under this relation.
-/

def TapeSim (c c' : Cfg) : Prop :=
  c.st = c'.st ∧ c.hd = c'.hd ∧ ∃ dl dr,
    c.tl = c'.tl ++ List.replicate dl .B ∧ c.tr = c'.tr ++ List.replicate dr .B

theorem tapeSim_refl (c : Cfg) : TapeSim c c :=
  ⟨rfl, rfl, 0, 0, by simp [List.replicate], by simp [List.replicate]⟩

theorem step_tapeSim (p : Prog) {c c' : Cfg} (h : TapeSim c c') :
    TapeSim (step p c) (step p c') := by
  obtain ⟨hst, hhd, dl, dr, htl, htr⟩ := h
  by_cases hab : c.st = p.acc ∨ c.st = p.rej
  · have hab' : c'.st = p.acc ∨ c'.st = p.rej := by rw [← hst]; exact hab
    unfold step
    rw [if_pos hab, if_pos hab']
    exact ⟨hst, hhd, dl, dr, htl, htr⟩
  · have hab' : ¬ (c'.st = p.acc ∨ c'.st = p.rej) := by rw [← hst]; exact hab
    cases ht : p.trans c.st c.hd with
    | none =>
      cases ht' : p.trans c'.st c'.hd with
      | none =>
        unfold step
        rw [if_neg hab, if_neg hab', ht, ht']
        exact ⟨hst, hhd, dl, dr, htl, htr⟩
      | some t =>
        rw [hst, hhd] at ht
        rw [ht] at ht'
        simp at ht'
    | some t =>
      cases ht' : p.trans c'.st c'.hd with
      | none =>
        rw [hst, hhd] at ht
        rw [ht] at ht'
        simp at ht'
      | some t' =>
        have hcong : p.trans c'.st c'.hd = p.trans c.st c.hd := by rw [hst, hhd]
        obtain ⟨s, b, d⟩ := t
        obtain ⟨s', b', d'⟩ := t'
        have hEq : some (s', b', d') = some (s, b, d) := by rw [← ht', hcong, ht]
        injection hEq with hEq2
        injection hEq2 with hs hEq3
        injection hEq3 with hb hd2
        rw [hs, hb, hd2] at ht'
        cases d with
        | L =>
          have e1 : step p c = match c.tl with
              | [] => ⟨s, [], Sym.B, b :: c.tr⟩
              | a :: l => ⟨s, l, a, b :: c.tr⟩ := by
            simp only [step, if_neg hab, ht]
            try rfl
          have e2 : step p c' = match c'.tl with
              | [] => ⟨s, [], Sym.B, b :: c'.tr⟩
              | a :: l => ⟨s, l, a, b :: c'.tr⟩ := by
            simp only [step, if_neg hab', ht']
            try rfl
          rw [e1, e2]
          cases hEq1 : c.tl with
          | nil =>
            cases hEq2 : c'.tl with
            | nil =>
              have hdl : dl = 0 := by
                rw [hEq1, hEq2, List.nil_append] at htl
                cases dl with
                | zero => rfl
                | succ dl' => rw [List.replicate_succ] at htl; simp at htl
              subst hdl
              refine ⟨rfl, rfl, 0, dr, ?_, ?_⟩
              · simp [List.replicate]
              · rw [htr, List.cons_append]
            | cons a' l' =>
              rw [hEq1, hEq2] at htl
              simp at htl
          | cons a l =>
            cases hEq2 : c'.tl with
            | nil =>
              rw [hEq1, hEq2, List.nil_append] at htl
              cases dl with
              | zero => simp at htl
              | succ dl' =>
                rw [List.replicate_succ] at htl
                injection htl with ha hl
                subst ha
                refine ⟨rfl, rfl, dl', dr, ?_, ?_⟩
                · rw [hl]
                  rfl
                · rw [htr, List.cons_append]
            | cons a' l' =>
              rw [hEq1, hEq2, List.cons_append] at htl
              injection htl with ha hl
              subst ha
              refine ⟨rfl, rfl, dl, dr, hl, ?_⟩
              rw [htr, List.cons_append]
        | R =>
          have e1 : step p c = match c.tr with
              | [] => ⟨s, b :: c.tl, Sym.B, []⟩
              | a :: r => ⟨s, b :: c.tl, a, r⟩ := by
            simp only [step, if_neg hab, ht]
            try rfl
          have e2 : step p c' = match c'.tr with
              | [] => ⟨s, b :: c'.tl, Sym.B, []⟩
              | a :: r => ⟨s, b :: c'.tl, a, r⟩ := by
            simp only [step, if_neg hab', ht']
            try rfl
          rw [e1, e2]
          cases hEq1 : c.tr with
          | nil =>
            cases hEq2 : c'.tr with
            | nil =>
              have hdr : dr = 0 := by
                rw [hEq1, hEq2, List.nil_append] at htr
                cases dr with
                | zero => rfl
                | succ dr' => rw [List.replicate_succ] at htr; simp at htr
              subst hdr
              refine ⟨rfl, rfl, dl, 0, ?_, ?_⟩
              · rw [htl, List.cons_append]
              · simp [List.replicate]
            | cons a' r' =>
              rw [hEq1, hEq2] at htr
              simp at htr
          | cons a r =>
            cases hEq2 : c'.tr with
            | nil =>
              rw [hEq1, hEq2, List.nil_append] at htr
              cases dr with
              | zero => simp at htr
              | succ dr' =>
                rw [List.replicate_succ] at htr
                injection htr with ha hr
                subst ha
                refine ⟨rfl, rfl, dl, dr', ?_, ?_⟩
                · rw [htl, List.cons_append]
                · rw [hr]
                  rfl
            | cons a' r' =>
              rw [hEq1, hEq2, List.cons_append] at htr
              injection htr with ha hr
              subst ha
              refine ⟨rfl, rfl, dl, dr, ?_, hr⟩
              rw [htl, List.cons_append]

theorem runN_tapeSim (p : Prog) {c c' : Cfg} (h : TapeSim c c') :
    ∀ k, TapeSim (runN p c k) (runN p c' k) := by
  intro k
  induction k generalizing c c' with
  | zero => exact h
  | succ k ih => exact ih (step_tapeSim p h)

theorem accepts_tapeSim (p : Prog) {c c' : Cfg} (h : TapeSim c c') (t : Nat) :
    AcceptsGen p c t ↔ AcceptsGen p c' t := by
  have hst' := (runN_tapeSim p h t).1
  unfold AcceptsGen
  constructor
  · intro ha
    rw [← hst'] at ⊢
    exact ha
  · intro ha
    rw [hst'] at ⊢
    exact ha

theorem rejects_tapeSim (p : Prog) {c c' : Cfg} (h : TapeSim c c') (t : Nat) :
    RejectsGen p c t ↔ RejectsGen p c' t := by
  have hst' := (runN_tapeSim p h t).1
  unfold RejectsGen
  constructor
  · intro ha
    rw [← hst'] at ⊢
    exact ha
  · intro ha
    rw [hst'] at ⊢
    exact ha

/-! ## Absorbing halt states and monotonicity -/

theorem step_absorb_acc (p : Prog) (c : Cfg) (h : c.st = p.acc) : step p c = c := by
  unfold step
  rw [if_pos (by rw [h]; exact Or.inl rfl)]

theorem step_absorb_rej (p : Prog) (c : Cfg) (h : c.st = p.rej) : step p c = c := by
  unfold step
  rw [if_pos (by rw [h]; exact Or.inr rfl)]

theorem runN_absorb_acc (p : Prog) (c : Cfg) (h : c.st = p.acc) : ∀ d, runN p c d = c := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show runN p (step p c) d = c
    rw [step_absorb_acc p c h]
    exact ih

theorem runN_absorb_rej (p : Prog) (c : Cfg) (h : c.st = p.rej) : ∀ d, runN p c d = c := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show runN p (step p c) d = c
    rw [step_absorb_rej p c h]
    exact ih

theorem runN_step_sync (p : Prog) (c : Cfg) : ∀ K, runN p (step p c) K = runN p c (K + 1) := by
  intro K
  induction K generalizing c with
  | zero => rfl
  | succ K ih =>
    show runN p (step p (step p c)) K = runN p c (K + 2)
    rw [ih (step p c)]
    rfl

theorem accepts_mono (p : Prog) (c : Cfg) :
    ∀ t t', t ≤ t' → AcceptsGen p c t → AcceptsGen p c t' := by
  intro t t' hle hac
  have hd : t' = t + (t' - t) := by omega
  unfold AcceptsGen at hac ⊢
  rw [hd, runN_add, runN_absorb_acc p (runN p c t) hac (t' - t)]
  exact hac

theorem rejects_mono (p : Prog) (c : Cfg) :
    ∀ t t', t ≤ t' → RejectsGen p c t → RejectsGen p c t' := by
  intro t t' hle hac
  have hd : t' = t + (t' - t) := by omega
  unfold RejectsGen at hac ⊢
  rw [hd, runN_add, runN_absorb_rej p (runN p c t) hac (t' - t)]
  exact hac

end Pnp
