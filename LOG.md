# LOG.md — Chronological research diary (English)

All times UTC on 2026-12-25. The sandbox had 2 vCPU, 8 GB free disk (later reduced by toolchain/cache to ~4 GB usable), gcc 14.2, 4 GB RAM.

## Phase 0 — Literature triage (start of session)
- Read the task; verified the GitHub token from the uploaded file (`upload/api for github.txt`) against `GET /user` without printing it: identity `matinsizen`, classic token scope `repo`, fine-grained token active. Note: the `GITHUB_TOKEN` environment variable named in the mission was **not set**; the token was sourced from the uploaded file at runtime instead.
- Ran 8 targeted web searches (script `scripts/search.py`). Key finds: Mathlib issue #35366 (P/NP on `TM1`, open, Feb 2026) — concurrent prior art; Gäher–Kunze ITP 2021 Cook–Levin in Coq; arXiv 2606.03194 claiming a machine-checked P = NP (unverified, treated as open); Alasli 2025 barrier survey; Williams JACM 2014 + SIAM 2025. Wrote [`LITERATURE.md`](../LITERATURE.md).

## Phase 1 — Candidate approaches
- Enumerated and scored 12 approaches (barrier evasion / tractability / novelty); chose the formalization-first lane. Wrote [`APPROACHES.md`](../APPROACHES.md).

## Phase 2 — Lean scaffolding (long, with real failures)
- Installed elan 4.5.0 into in-project `ELAN_HOME` (no home dotfiles, per sandbox policy).
- **Failure 1 (environment):** attempted Mathlib v4.37.1; the dependency clone plus cached oleans filled the 10 GB disk (ENOSPC during `lake exe cache get`; even the shell's stdout capture died). **Pivot:** core-only Lean; all needed lemmas re-proved by hand in `Pnp/NatExtra.lean`. This also made CI ~2 minutes instead of ~20.
- Built the TM model over a 4-symbol alphabet with absorbing accept/reject states, fuel-based `runN`, `runN_add`, `TapeSim` blank-padding equivalence and its step/runN invariance. Iterated ~12 compile rounds; errors included wrong `Nat.add` orientation expectations, `rw` through unreduced matches, and `subst` eliminating the wrong side.
- Proved `p_sub_np` (P ⊆ NP) using robust decidability; fixed `Iff` projections (`mp/mpr`), implicit-`α` synthesis on `[]`, and a missing `{i : Nat}` binder.
- Proved the explicit diagonal theorem `exists_hard_table` (little-endian `code_le`/`decode_le` bijection, `mkTable`, contradiction by `Bool` case split). Iterated ~8 rounds; notable fixes: `List.append_nil` vs `List.nil_append`, the false lemma `(l ++ [a]).tail = l` (replaced by `List.tail_cons` reasoning), unnamed IH binders.
- Formalized the Razborov–Rudich statement skeleton (`LargeAt`/`ConstructiveAt`/`NaturalAt`/`UsefulAgainst`/`NaturalProofsBarrierHypothesis`).
- Built `composeProg` (parity-separated state families) and proved `step_compose_simF`, `runN_compose_simF`, `slide_adv_R`, `slide_adv_L`, plus `getD_drop_zero`, `getD_ge`, `drop_tail`, `rev_take_succ`, `drop_cons_getD`. Iterated ~10 rounds; one real logic bug found and fixed mid-way: the composed machine's state dispatch initially let even F-states fall through to the G-case.
- **Attempted `red_trans`** (transitivity of `PolyRed`) within a timebox; the scan/rewind phase runs and polytime composition were **not completed**. The exact remaining subgoals are recorded verbatim in [`docs/attic/red_trans_attempt.md`](../docs/attic/red_trans_attempt.md). Stopped by the documented timebox, not by an impossibility argument.

## Phase 3 — C experiments
- Wrote `c_experiments/dpll_scaling/dpll.c` (counter-based DPLL, unit propagation to fixpoint, most-occurrences branching). **Failure 2 (correctness):** the first version's per-clause satisfaction flags could go stale, causing false conflicts (all instances "UNSAT" with 1 decision); redesigned to recompute flags at every propagation step, making the solver sound and complete. Also fixed a missing `unassigned_in` initialization and a `clock_gettime` feature-macro issue.
- Full sweep: 1400 instances (n = 10…50, ratio 4.26, 200/n) → [`data/dpll_scaling.csv`](../data/dpll_scaling.csv). Mean decisions 7.2 → 98.8 across n = 10 → 50; SAT fraction 0.81 → 0.57; no timeouts.
- Wrote `c_experiments/circuit_minsize/minsize.c` (exact BFS minimal circuit size, basis AND/OR/NOT/INPUT/CONST, all 256 functions on n = 3) → [`data/circuit_minsize_n3.csv`](../data/circuit_minsize_n3.csv). Histogram: 5/9/38/114/88/2 functions at 0–5 gates.
- `scripts/analyze.py` produced [`data/dpll_summary.csv`](../data/dpll_summary.csv) and the findings block; **Failure 3 (cosmetic):** an f-string brace bug and a CSV-header parse bug in the analysis script, both fixed.

## Phase 5 — Publication
- Wrote README (SEO headings, badges, FAQ, anti-hype section), RESULTS, BARRIERS, METHODOLOGY, CITATION.cff, LICENSE (MIT), `.github/workflows/ci.yml` (lean-action build + hygiene check + C smoke tests).
- Computed SHA-256 checksums (`data/SHA256SUMS`), initialized the repo, pushed to `github.com/matinsizen/p-vs-np-research`, set topics, tagged a prerelease `v0.1.0`. The remote URL was sanitized after push so the token is not persisted in `.git/config`.
- CI status at handoff: **the workflow file could not be pushed** — both provided tokens lack the `workflow` scope (classic PAT: only `repo`; fine-grained PAT: 403 on workflow-file push, and the Contents API rejected the upload with "Resource not accessible by personal access token"). `.github/workflows/ci.yml` is complete in the repository snapshot (local tree + `download/p-vs-np-research-snapshot.zip`) and will activate CI on the first push made by a token with `workflow` scope. This is the one mission item not fully satisfied, for a credential-permission reason outside our control.
- Final verification performed: `git log --oneline` (clean history, no force-pushes), `GET /repos/matinsizen/p-vs-np-research` → visibility public, topics set (10), release `v0.1.0` published, remote URL sanitized in `.git/config`.

## Known limitations at handoff
1. `red_trans` unfinished (see the attic note for exact subgoals).
2. The robust-decider ⟵ ordinary-decider bridge (delimiter scan-and-wipe) is standard but not formalized — see `docs/FAITHFULNESS.md`.
3. Zenodo DOI could not be minted (no account credentials in the sandbox); `CITATION.cff` is ready and the README badge marks it pending.
4. GitHub Pages was not enabled (optional step; timeboxed out).
