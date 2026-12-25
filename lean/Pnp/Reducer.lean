import Pnp.NatExtra
import Pnp.Machine
import Pnp.PnpDefs

/-!
# Reducer: polynomial-time many-one reductions

Output convention (`ComputesIn`): a reducer machine `P` computing `f` halts
(in its absorbing accept state) with its head at the **left edge** and tape
content `inputTape (f x) ++ [Sep] ++ replicate d B`. The `Sep` delimiter makes
the output self-delimiting regardless of the halt position convention; the
left-edge requirement makes composition simple.

`composeProg F G` builds the composed machine: run `F` (states `2·s`), on the
`F`-halt state scan right to the `Sep`, wipe it, rewind to the left edge, then
simulate `G` (states `2·s + 12001`). Wrapper states `10001` (scan right),
`10003` (rewind left) are odd, `F`-states even, `G`-states `≥ 12001` odd, so
the three families are disjoint for arbitrary `F, G`.
-/

namespace Pnp

/-- Wrapper state: scanning right for the delimiter. -/
def WS_SCAN : Nat := 10001
/-- Wrapper state: rewinding left to the start of the output. -/
def WS_REW : Nat := 10003
/-- Offset for the simulated `G`-states. -/
def OFF_G : Nat := 12001

/-- Left-edge initialization of a machine with start state `st` on tape `T`. -/
def initSt (st : Nat) (T : List Sym) : Cfg :=
  match T with
  | [] => ⟨st, [], .B, []⟩
  | a :: l => ⟨st, [], a, l⟩

/-- Configuration with head at position `i` of tape content `T`. -/
def slide (st : Nat) (T : List Sym) (i : Nat) : Cfg :=
  ⟨st, (T.take i).reverse, T.getD i .B, T.drop (i + 1)⟩

theorem slide_zero (st : Nat) (T : List Sym) : slide st T 0 = initSt st T := by
  cases T with
  | nil => rfl
  | cons a l => rfl

theorem getD_drop_zero {α : Type} (l : List α) (k : Nat) (d : α) :
    (l.drop k).getD 0 d = l.getD k d := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => simp [List.drop, List.getD]
    | cons a l' =>
      show (l'.drop k).getD 0 d = l'.getD k d
      exact ih l'


theorem getD_ge {α : Type} (l : List α) (k : Nat) (d : α) (h : l.length ≤ k) :
    l.getD k d = d := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons a l' => simp at h
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a l' =>
      show l'.getD k d = d
      exact ih l' (by simp only [List.length_cons] at h; omega)

theorem drop_tail {α : Type} (l : List α) (k : Nat) :
    l.drop (k + 2) = (l.drop (k + 1)).tail := by
  induction k generalizing l with
  | zero => cases l with
    | nil => rfl
    | cons a l' => cases l' with
      | nil => rfl
      | cons b l'' => rfl
  | succ k ih => cases l with
    | nil => rfl
    | cons a l' =>
      show l'.drop (k + 2) = (l'.drop (k + 1)).tail
      exact ih l'

theorem slide_adv_R {C : Prog} {T : List Sym} {st s' : Nat} {i : Nat}
    (hi : i < T.length) (hst : st ≠ C.acc) (hst2 : st ≠ C.rej)
    (hstep : C.trans st (T.getD i .B) = some (s', T.getD i .B, Dir.R)) :
    step C (slide st T i) = slide s' T (i + 1) := by
  have habs : ¬ (st = C.acc ∨ st = C.rej) := by
    intro hc
    rcases hc with h | h
    · exact hst h
    · exact hst2 h
  have hT : (T.take (i + 1)).reverse = T.getD i Sym.B :: (T.take i).reverse :=
    rev_take_succ hi Sym.B
  unfold slide step
  rw [if_neg habs, show i + 1 + 1 = i + 2 from by omega]
  simp only [hstep]
  cases hdrop : T.drop (i + 1) with
  | nil =>
    have htr : T.drop (i + 2) = ([] : List Sym) := by
      rw [drop_tail T i, hdrop]
      rfl
    rw [hT, ← getD_drop_zero T (i + 1) Sym.B, hdrop, htr]
    rfl
  | cons a r =>
    have htl2 : T.drop (i + 2) = r := by
      rw [drop_tail T i, hdrop]
      rfl
    rw [hT, ← getD_drop_zero T (i + 1) Sym.B, hdrop, htl2]
    rfl

theorem slide_adv_L {C : Prog} {T : List Sym} {st s' : Nat} {i : Nat}
    (hi : 1 ≤ i) (hilt : i < T.length) (hst : st ≠ C.acc) (hst2 : st ≠ C.rej)
    (hstep : C.trans st (T.getD i .B) = some (s', T.getD i .B, Dir.L)) :
    step C (slide st T i) = slide s' T (i - 1) := by
  have habs : ¬ (st = C.acc ∨ st = C.rej) := by
    intro hc
    rcases hc with h | h
    · exact hst h
    · exact hst2 h
  have him1 : i - 1 < T.length := by omega
  have hi1 : i - 1 + 1 = i := by omega
  have h1' : (T.take (i - 1 + 1)).reverse = T.getD (i - 1) Sym.B :: (T.take (i - 1)).reverse :=
    rev_take_succ him1 Sym.B
  rw [hi1] at h1'
  have htr : T.getD i Sym.B :: T.drop (i + 1) = T.drop i :=
    (drop_cons_getD hilt Sym.B).symm
  unfold slide step
  rw [if_neg habs, show i - 1 + 1 = i from by omega]
  simp only [hstep]
  simp only [h1', htr]

/-! ## Reductions: the output convention and the composed machine -/

/-- A reducer machine `P` computes `f` in time `T`: for every input `x` it
halts (absorbing accept state) within `T x` steps with its head at the left
edge and tape content `inputTape (f x) ++ [Sep] ++ replicate d B`. -/
def ComputesIn (P : Prog) (f : List Bool → List Bool) (T : List Bool → Nat) : Prop :=
  ∀ x : List Bool, ∃ t ≤ T x,
    (runN P (initP P x) t).st = P.acc ∧
    (runN P (initP P x) t).tl = [] ∧
    ∃ d, contentOf (runN P (initP P x) t) = inputTape (f x) ++ [Sym.Sep] ++ List.replicate d .B

/-- Polynomial-time many-one reduction `L ≤p M`. -/
structure PolyRed (L M : Lang) where
  f : List Bool → List Bool
  P : Prog
  c : Nat
  k : Nat
  hk : 1 ≤ k
  computes : ComputesIn P f (fun x => c * (x.length + 1) ^ k)
  correct : ∀ x, L x ↔ M (f x)

/-- The composed machine for `F` followed by `G`: `F`-states are even (`2·s`),
wrapper states odd (`10001` scan right, `10003` rewind left), `G`-states are
`2·s + 12001`. On the `F`-halt state the machine scans right to the `Sep`,
wipes it, rewinds to the left edge and starts simulating `G`. -/
def composeProg (F G : Prog) : Prog :=
  { trans := fun s sym =>
      if s = 2 * F.acc ∨ s = 2 * F.rej then some (WS_SCAN, sym, Dir.R)
      else if s = WS_SCAN then
        match sym with
        | .S0 | .S1 => some (WS_SCAN, sym, Dir.R)
        | .Sep => some (WS_REW, .B, Dir.L)
        | .B => some (WS_REW, sym, Dir.L)
      else if s = WS_REW then
        match sym with
        | .S0 | .S1 => some (WS_REW, sym, Dir.L)
        | .Sep | .B => some (2 * G.start + OFF_G, sym, Dir.R)
      else if s % 2 = 0 then
        match F.trans (s / 2) sym with
        | none => none
        | some (s', b, d) => some (2 * s', b, d)
      else
        match G.trans ((s - OFF_G) / 2) sym with
        | none => none
        | some (s', b, d) => some (2 * s' + OFF_G, b, d)
    , start := 2 * F.start
    , acc := 2 * G.acc + OFF_G
    , rej := 2 * G.rej + OFF_G
    , hne := by
        have := G.hne
        intro h
        exact this (by omega) }

/-- Relabeling of an `F`-configuration into composed-machine coordinates. -/
def relF (F : Prog) (c : Cfg) : Cfg := ⟨2 * c.st, c.tl, c.hd, c.tr⟩

/-- While `F` has not halted, the composed machine simulates it exactly. -/
theorem step_compose_simF (F G : Prog) {s : Nat} (h1 : s ≠ F.acc) (h2 : s ≠ F.rej)
    (tl : List Sym) (hd : Sym) (tr : List Sym) :
    step (composeProg F G) ⟨2 * s, tl, hd, tr⟩ =
      relF F (step F ⟨s, tl, hd, tr⟩) := by
  have habs : ¬ (2 * s = 2 * F.acc ∨ 2 * s = 2 * F.rej) := by
    intro hc
    rcases hc with h | h
    · exact h1 (by omega)
    · exact h2 (by omega)
  have hev : 2 * s % 2 = 0 := by omega
  have hscan : 2 * s ≠ WS_SCAN := by unfold WS_SCAN; omega
  have hrew : 2 * s ≠ WS_REW := by unfold WS_REW; omega
  have habs2 : ¬ (2 * s = 2 * G.acc + OFF_G ∨ 2 * s = 2 * G.rej + OFF_G) := by
    unfold OFF_G
    omega
  have hdiv : 2 * s / 2 = s := by omega
  unfold step composeProg relF
  simp only []
  rw [if_neg habs2, if_neg habs, if_neg hscan, if_neg hrew, if_pos hev, hdiv]
  have hF : ¬ (s = F.acc ∨ s = F.rej) := by
    intro hc
    rcases hc with h | h
    · exact h1 h
    · exact h2 h
  rw [if_neg hF]
  cases hf : F.trans s hd with
  | none => rfl
  | some t =>
    obtain ⟨s', b, d⟩ := t
    cases d with
    | L =>
      cases tl with
      | nil => rfl
      | cons a l => rfl
    | R =>
      cases tr with
      | nil => rfl
      | cons a r => rfl

theorem runN_compose_simF (F G : Prog) (c : Cfg) (K : Nat)
    (hno : ∀ j, j ≤ K → (runN F c j).st ≠ F.acc ∧ (runN F c j).st ≠ F.rej) :
    runN (composeProg F G) (relF F c) K = relF F (runN F c K) := by
  induction K generalizing c with
  | zero => rfl
  | succ K ih =>
    have h0 := hno 0 (Nat.zero_le _)
    have hstep := step_compose_simF F G (s := c.st) h0.1 h0.2 c.tl c.hd c.tr
    have heta : step F ⟨c.st, c.tl, c.hd, c.tr⟩ = step F c := rfl
    have hno' : ∀ j, j ≤ K →
        (runN F (step F c) j).st ≠ F.acc ∧ (runN F (step F c) j).st ≠ F.rej := by
      intro j hj
      have hsync : runN F (step F c) j = runN F c (j + 1) := runN_step_sync F c j
      exact ⟨by rw [hsync]; exact (hno (j + 1) (by omega)).1,
             by rw [hsync]; exact (hno (j + 1) (by omega)).2⟩
    show runN (composeProg F G) (step (composeProg F G) (relF F c)) K =
      relF F (runN F c (K + 1))
    simp only [relF]
    rw [hstep, heta, ih (step F c) hno', runN_step_sync F c K]
    rfl

end Pnp