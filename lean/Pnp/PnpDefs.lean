import Pnp.Machine

/-!
# PnpDefs: the complexity classes P and NP, and P ⊆ NP

Languages are predicates on bit-strings. A language is in **P** if some program
*robustly* decides it in polynomial time: correctly on the canonical input tape
*and* on every verifier-style tape `inputTape x ++ [Sep] ++ inputTape w`
(arbitrary `w`), with blank-padded variants covered by `TapeSim` invariance.
Robustness makes every P-decider directly usable as an NP verifier, which is
how `p_sub_np` is proved. See `docs/FAITHFULNESS.md` for the interpretive
contract of these definitions.
-/

namespace Pnp

/-- A language: a predicate on bit-strings. -/
def Lang := List Bool → Prop

/-- Standard polynomial running time bound. -/
def PolyTime (T : List Bool → Nat) : Prop :=
  ∃ c k, 1 ≤ k ∧ ∀ x : List Bool, T x ≤ c * (x.length + 1) ^ k

/-- Robust polynomial-time decidability (see module docstring). -/
structure RobustDecides (D : Prog) (L : Lang) (c k : Nat) : Prop where
  hk : 1 ≤ k
  std : ∀ x, (L x ↔ AcceptsGen D (initS D (inputTape x)) (c * (x.length + 1) ^ k))
        ∧ (¬ L x ↔ RejectsGen D (initS D (inputTape x)) (c * (x.length + 1) ^ k))
  ver : ∀ x w, (L x ↔ AcceptsGen D (initS D (encIn x w)) (c * (x.length + w.length + 1) ^ k))
        ∧ (¬ L x ↔ RejectsGen D (initS D (encIn x w)) (c * (x.length + w.length + 1) ^ k))

/-- The class P (as defined in this development). -/
def InP (L : Lang) : Prop := ∃ D c k, RobustDecides D L c k

/-- The class NP: polynomial-time verifiers with polynomially bounded
certificates. -/
def InNP (L : Lang) : Prop :=
  ∃ V c k j, 1 ≤ k ∧ ∀ x,
    (L x ↔ ∃ w, w.length ≤ (x.length + 1) ^ j ∧
      ∃ t ≤ c * (x.length + w.length + 1) ^ k, AcceptsGen V (initS V (encIn x w)) t)

/-- **Theorem (P ⊆ NP).** A robust P-decider is an NP verifier that ignores its
certificate: take `w = []`. -/
theorem p_sub_np : ∀ L, InP L → InNP L := by
  intro L hL
  obtain ⟨D, c, k, hD⟩ := hL
  obtain ⟨hk, std, ver⟩ := hD
  refine ⟨D, c, k, 1, hk, ?_⟩
  intro x
  constructor
  · intro h
    refine ⟨[], ?_, c * (x.length + 1) ^ k, ?_, ?_⟩
    · show 0 ≤ (x.length + 1) ^ 1
      rw [Nat.pow_one]
      exact Nat.zero_le _
    · show c * (x.length + (List.nil : List Bool).length + 1) ^ k ≤ c * (x.length + 1) ^ k
      exact Nat.le_refl _
    · exact (ver x []).1.mp h
  · intro h
    obtain ⟨w, hw, t, ht, hac⟩ := h
    have hac' : AcceptsGen D (initS D (encIn x w)) (c * (x.length + w.length + 1) ^ k) :=
      accepts_mono D (initS D (encIn x w)) t _ ht hac
    exact (ver x w).1.mpr hac'

end Pnp
