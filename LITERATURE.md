# LITERATURE.md — Prior Work and Citations

This document catalogs the literature surveyed in **Phase 0** of this project, organized by category, with links to sources we actually consulted. Every claim in this repository is traceable to a Lean file, a C experiment, or one of the works cited here. The survey was performed on **2026-12-25** using targeted web searches (queries logged in `LOG.md`).

---

## 1. Foundations: the P vs NP problem

| Work | Why it matters | Link |
|---|---|---|
| S. A. Cook, *The complexity of theorem-proving procedures*, STOC 1971 | Defined NP-completeness; proved SAT is NP-hard (Cook–Levin). | [Wikipedia: Cook–Levin theorem](https://en.wikipedia.org/wiki/Cook%E2%80%93Levin_theorem) |
| L. A. Levin, *Universal search problems*, 1973 | Independent discovery of NP-completeness. | [Wikipedia: P vs NP problem](https://en.wikipedia.org/wiki/P_versus_NP_problem) |
| R. M. Karp, *Reducibility among combinatorial problems*, 1972 | 21 NP-complete problems; standardized polynomial-time many-one reductions. | [Wikipedia: Karp's 21 problems](https://en.wikipedia.org/wiki/Karp%27s_21_NP-complete_problems) |
| S. Aaronson, *P=?NP* (survey) | Accessible state-of-the-art survey; explicitly lists relativization, natural proofs, and algebrization as the barriers any proof must overcome. | [scottaaronson.com/papers/pnp.pdf](https://www.scottaaronson.com/papers/pnp.pdf) |

**Status of the problem as of this writing (2026-12-25): open.** Claimed resolutions appear regularly; none has survived scrutiny — see §6.

## 2. The three barriers (the reason this problem is hard)

| Work | Barrier | Key statement | Link |
|---|---|---|---|
| T. Baker, J. Gill, R. Solovay, *Relativizations of the P=?NP question*, SIAM J. Comput. 1975 | **Relativization** | There are oracles A, B with P^A = NP^A and P^B ≠ NP^B; any proof technique that relativizes (works verbatim when machines get an oracle tape) cannot settle P vs NP. | [Wikipedia: P vs NP problem](https://en.wikipedia.org/wiki/P_versus_NP_problem) |
| A. A. Razborov, S. Rudich, *Natural proofs*, STOC 1994 / JCSS 1997 | **Natural proofs** | A lower-bound proof is *natural* if its combinatorial property is (i) constructive (polytime checkable on truth tables) and (ii) large (satisfied by a noticeable fraction of all functions). Under standard cryptographic assumptions (pseudorandom generators / one-way functions), no natural property can separate P/poly from hard functions — so natural proofs cannot prove P ≠ NP. | [Wikipedia: Natural proof](https://en.wikipedia.org/wiki/Natural_proof) |
| S. Aaronson, A. Wigderson, *Algebrization: A new barrier in complexity theory*, STOC 2008 / ToCT 2009 | **Algebrization** | Extends relativization: techniques that treat oracle values as polynomial algebraic objects (arithmetization-style) still fail; many post-1990 techniques algebraize and therefore cannot resolve P vs NP. | [scottaaronson.com/papers/alg.pdf](https://www.scottaaronson.com/papers/alg.pdf) |
| T. Y. Chow, *Almost-natural proofs*, 2008 | Barrier refinement | Quantifies how much "naturalness" must be given up; even slightly relaxed natural properties face the barrier. | [arXiv:0805.1385](https://arxiv.org/abs/0805.1385) |
| M. Alasli, *An Intrinsic Barrier for Resolving P = NP*, 2025 | Recent synthesis | Catalogues how relativization, natural proofs and algebrization jointly constrain candidate resolutions. | [arXiv:2508.13200](https://arxiv.org/pdf/2508.13200) |
| L. Gasarch (blog), *Natural Proofs is Not the Barrier You Think It Is*, 2024 | Counterpoint | Argues natural proofs is primarily a barrier for truth-table-checkable property arguments against P/poly, not a universal veto — nuance we adopt in `BARRIERS.md`. | [blog.computationalcomplexity.org](https://blog.computationalcomplexity.org/2024/09/natural-proofs-is-not-barrier-you-think.html) |

## 3. Circuit complexity and lower bounds (the main battlefield for P ≠ NP)

| Work | Result | Relevance here | Link |
|---|---|---|---|
| C. E. Shannon, *The synthesis of two-terminal switching circuits*, Bell Syst. Tech. J. 1949 | **Counting argument**: almost all n-bit Boolean functions require circuits of size ≈ 2^n/n; the hard part is explicit construction. | We formalize the information-theoretic core of this argument in Lean (`Pnp/Counting.lean`) and show precisely why it cannot produce an explicit hard function. | [Wikipedia: Circuit complexity](https://en.wikipedia.org/wiki/Circuit_complexity) |
| O. B. Lupanov, 1958 | Upper bound matching Shannon up to a factor ≈ 2: every n-input function has circuits of size ≤ 2^n/n·(1+o(1)). | Shows the counting bound is essentially tight for worst-case functions. | via [Wikipedia: Circuit complexity](https://en.wikipedia.org/wiki/Circuit_complexity) |
| A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean functions*, 1985 | First strong exponential monotone lower bounds (clique) — and, tellingly, these proofs naturalize (a central example in Razborov–Rudich). | The cautionary exemplar: even great lower-bound technology can be natural. | [Wikipedia: Natural proof](https://en.wikipedia.org/wiki/Natural_proof) |
| J. Håstad, *Computational limitations of small-depth circuits*, 1986 | Switching lemma; exponential AC⁰ lower bounds. | Depth-restricted results do not lift to unrestricted circuits. | [Wikipedia: Switching lemma](https://en.wikipedia.org/wiki/Switching_lemma) |
| R. Williams, *Nonuniform ACC Circuit Lower Bounds*, JACM 2014 | **NEXP ⊄ ACC⁰** via the *algorithmic method*: faster circuit-SAT algorithms imply lower bounds. | The most successful modern program; reaches NEXP, not NP. The method is *non-natural* (uses satisfiability structure, not truth-table properties) — our recommended future direction in `APPROACHES.md`. | [people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf) |
| R. R. Williams, *The Orthogonal Vectors Conjecture and Nonuniform Circuit Lower Bounds*, SIAM J. Comput. 2025 | Extends the algorithms-to-lower-bounds pipeline. | Confirms the program is active but still far from NP. | [epubs.siam.org](https://epubs.siam.org/doi/10.1137/24M1718299) |

## 4. Algebraic and geometric approaches

| Work | Approach | Status | Link |
|---|---|---|---|
| K. Mulmuley, M. Sohoni, *Geometric complexity theory I/II*, 2001/2008 | Reduce VP vs VNP (and hoped-for P vs NP) to existence of representation-theoretic "obstructions" (orbit closures of determinant vs permanent). | Program continues; no separation achieved so far. | [Wikipedia: GCT](https://en.wikipedia.org/wiki/Geometric_complexity_theory), [CACM overview](https://cacm.acm.org/research/the-gct-program-toward-the-p-vs-np-problem) |
| L. Valiant, *Completeness classes in algebra*, 1979 | Defines VP/VNP; permanent is VNP-complete. | The algebraic mirror of P vs NP; separating VP from VNP is itself open. | via [Wikipedia: GCT](https://en.wikipedia.org/wiki/Geometric_complexity_theory) |

## 5. Formalization of complexity theory in proof assistants (closest prior art to this repo)

| Work | What was done | Relation to this repo | Link |
|---|---|---|---|
| L. Gäher, F. Kunze (Saarland University), *Mechanising Complexity Theory: The Cook–Levin Theorem*, ITP 2021 | Full mechanized Cook–Levin (SAT is NP-complete) in **Coq**, using the call-by-value λ-calculus L as the machine model. | Strongest existing mechanization of NP-completeness. We do **not** re-prove Cook–Levin — we state it as a conjecture (`Pnp/Conjectures.lean`) and cite this work as evidence that it is mechanizable. | [ps.uni-saarland.de (PDF)](https://www.ps.uni-saarland.de/Publications/documents/GaeherKunze_2021_Cook-levin.pdf) |
| Mathlib issue **#35366**, *Step counting and complexity classes P/NP for TM1* (opened 2026-02-15, **still open**, not merged) | Defines `InP`, `InNP`, `DecidableInTime`, `IsPolynomial` on Mathlib's `Turing.TM1` model; proves `P ⊆ NP` with zero sorry; targets Mathlib v4.28.0-rc1. | **Concurrent prior art** for P ⊆ NP in Lean. Our development is independent, uses a self-contained single-tape machine (`Pnp/Machine.lean`) rather than `TM1`, and additionally formalizes reduction transitivity and the explicit-diagonal description-complexity theorem, which #35366 does not. We make **no novelty claim** over #35366 for P ⊆ NP itself. | [github.com/leanprover-community/mathlib4/issues/35366](https://github.com/leanprover-community/mathlib4/issues/35366) |
| *Verified Polynomial-Time Reductions in Lean 4*, Zenodo record 18273503 | Claims a Lean 4 framework for formalizing polynomial-time reductions. | Found in survey; we could not independently verify its build status; cited for completeness. | [zenodo.org/record/18273503](https://zenodo.org/records/18273503/files/paper4.pdf?download=1) |
| S. Haan, *Computer-Aided Verification of P/NP Proofs: A Survey*, 2024 | Surveys computer-aided attempts around P/NP, including independence-style analyses. | Confirms machine-checked analysis of *claimed* P/NP proofs is an active niche. | [epub.jku.at](https://epub.jku.at/obvulioa/download/pdf/12261171) |
| leanprover-community Zulip, *Computational Complexity Theory* topic | Community discussion of complexity libraries for Lean 4. | Background. | [Zulip archive](https://leanprover-community.github.io/archive/stream/113488-general/topic/Computational.20Complexity.20Theory.html) |
| cstheory.SE, *lean libs for theoretical computer science* | Practitioners note that Lean+TCS libraries are nascent. | Background. | [cstheory.stackexchange.com](https://cstheory.stackexchange.com/questions/57276/lean-libs-for-theoretical-computer-science) |

## 6. Claimed resolutions that did not survive scrutiny (cautionary prior art)

| Claim | Outcome | Link |
|---|---|---|
| V. Deolalikar (2010), "P ≠ NP" manuscript | Circulated widely; fatal flaws identified by the community within days (documented in the Wikipedia article). | [Wikipedia: P vs NP problem](https://en.wikipedia.org/wiki/P_versus_NP_problem) |
| N. Blum (2017), arXiv "A Solution of the P versus NP problem" | Author acknowledged the proof was flawed (gap in the Clique-vs-monomial argument); Blum later published a post-mortem on why the approximation method falls short. | [cstheory.SE discussion](https://cstheory.stackexchange.com/questions/38803/is-norbert-blums-2017-proof-that-p-ne-np-correct), [Blum 2017 post-mortem, arXiv:1708.03486](https://arxiv.org/abs/1708.03486) |
| T. S. Arthanari (2026), *Lean 4 Machine-Verified Proof of P = NP via the Pedigree*, arXiv:2606.03194 | Preprint claims P = NP via "pedigree polytope membership" reduced from TSP, with Lean 4 artifacts claimed as "zero sorry". Not peer-reviewed; the sufficiency direction of the polytope-membership criterion (an implicitly described, exponentially large polytope resolved by a single flow computation) is exactly the kind of step that must survive independent verification — it has none as of this writing. We treat **P vs NP as open** and list this as an unverified claim. | [arxiv.org/abs/2606.03194](https://arxiv.org/abs/2606.03194) |

**Lesson recorded in `BARRIERS.md`:** a machine-checked proof is only as faithful as its formalization. A Lean build with zero `sorry` can still prove a vacuous or mistranslated theorem — which is why this repository states each theorem's *interpretive contract* explicitly (`docs/FAITHFULNESS.md`) and why Phase 4 documents failed proof attempts with their exact Lean errors (`docs/attic/`, `data/lean_logs/`).

## 7. Identified open gaps (what this repository tries to occupy)

1. **No Lean 4 repository combines** a faithful machine model, P/NP/reduction definitions, proven inclusions (`P ⊆ NP`, closure under complement, reduction transitivity), an explicit diagonalization theorem for description systems, *and* machine-checked barrier scaffolding, with reproducible C experiments on the empirical side. Mathlib has Turing machines but (as of v4.37.1) no complexity classes; issue #35366 proposes P/NP but not the rest.
2. **Barrier claims are usually informal.** We know of no machine-checked formalization of even the *statement structure* of the natural-proofs barrier (constructivity + largeness ⇒ inapplicable against P/poly under PRG assumptions) in Lean 4. We formalize the skeleton (`Pnp/Barriers.lean`) and prove the parts that are provable outright (e.g., non-constructivity of the counting/diagonalization method for producing *explicit* hard functions — `Pnp/Counting.lean`).
3. **Empirical sanity checks for formal claims are rare.** Our C experiments (`c_experiments/`) numerically verify the exact constants of the diagonal/counting bound on small n and measure SAT hardness scaling, so the formal and computational halves cross-check each other.
