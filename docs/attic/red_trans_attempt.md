# Attic: red_trans attempt (transitivity of PolyRed) — status 2026-12-25

Attempted in Phase 4 within a timebox; **not completed**. What compiles and is proven is in `lean/Pnp/Reducer.lean`. This note records the exact remaining subgoals so the next session can continue mechanically.

## Verified so far
- `ComputesIn`, `PolyRed` definitions (delimiter-terminated output, left-edge halt).
- `composeProg F G` with parity-separated state families (F even, wrappers 10001/10003 odd, G = 2s+12001 odd).
- `step_compose_simF`, `runN_compose_simF`: the composed machine simulates `F` step-for-step until `F` halts.
- `slide_adv_R`, `slide_adv_L`: one-step execution of `slide st T i` configurations for right/left transitions under non-halt hypotheses.
- Helpers: `getD_drop_zero`, `getD_ge`, `drop_tail`, `rev_take_succ`, `drop_cons_getD`.

## Remaining subgoals (in proof order)
1. **Scan run (L1):** with content `T = inputTape (f x) ++ [Sep] ++ replicate d B` (f x's cells all S0/S1), prove
   `runN (composeProg F G) (slide WS_SCAN T 0) (T.length) = slide WS_REW T (|f x| + 1)`
   by induction over the output cells using `slide_adv_R` per step and the `Sep` transition `(WS_REW, B, L)`.
2. **Rewind run (L2):** prove
   `runN (composeProg F G) (slide WS_REW T (|f x| + 1)) (|f x| + 1) = ⟨2 * G.start + OFF_G, [B], T.getD 0 B, T.drop 1 ++ replicate d B⟩`
   by induction using `slide_adv_L`; the landing configuration is `TapeSim`-equivalent to `initSt (2 * G.start + OFF_G) (inputTape (f x))` — cite `accepts_tapeSim`/`rejects_tapeSim` to transfer `G`'s robust decidability guarantee.
3. **Assembly:** combine `runN_compose_simF` (up to the F-halt time `t`), L1, L2, and `PolyRed.correct` for both reductions to get: `L ≤p M`, `M ≤p K` ⟹ `∃ r : PolyRed L K` (composition `g ∘ f`).
4. **Time composition:** from `t ≤ c1 (n+1)^k1`, output length `|f x| ≤ |x| + t` (from `runN_len`), and `T_G` bound, derive the composed bound `c3 (n+1)^{k3}` — needs the `NatExtra` power lemmas plus an absorption step for the linear scan cost.

## Why it stopped
Session timebox (documented in LOG.md), not an impossibility result. Nothing in the barrier analysis blocks this lane.
