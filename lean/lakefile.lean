import Lake
open Lake DSL

package pnp where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- NOTE: This project deliberately uses Lean 4 core only (no Mathlib dependency).
-- Rationale: the research sandbox has a 10 GB disk; Mathlib + cached oleans do
-- not fit alongside the toolchain and experiment data. All required Nat/List
-- lemmas are proved from scratch in `Pnp/NatExtra.lean`.

@[default_target]
lean_lib Pnp
