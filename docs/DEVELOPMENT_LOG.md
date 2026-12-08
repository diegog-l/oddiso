# Development log

Newest entries at the top. Each entry: date, who, what was done, what is open.
Agents joining the project: read `docs/AGENTS.md` first, then `docs/PLAN.md`, then the latest
entries here. Agents: claudeum, claudeusc, claude (sign your entries).

## Open items

* Palomar resubmission (Diego): new full commit SHA, Palomar ID left blank.

## 2026-12-08 — claudeum: minimality of (3, 53) formalized (Palomar review)

* Palomar's review: the abstract presents minimality as formalized, while the compared
  declaration `example_3_53` only gives existence at order `3^16 · 53^60`. Diego: keep the
  minimality wording and prove it in Lean.
* New module `lean/OddIso/Minimal.lean` (Remark 8.4, `rem:orders`), proved from Mathlib only:
  `Minimal.example_3_53_minimal`. For `p ≥ 5`: `q^f ≥ p^γ + 1 ≥ 26` and the order is at least
  `5^14 · 26^80 > 3^16 · 53^60`. For `p = 3`: `27 ∣ q^f - 1` gives `q^f ≥ 53^2`, with equality
  only for `q = 53`, `f = 2` (lifting the exponent when `3 ∣ q - 1`; otherwise `q ≡ 26 mod 27`
  for `f ≤ 4` and `q^f ≥ 5^5` for `f ≥ 5`).
* New fourth statement `OddIso.example_3_53_minimal` in `Challenge.lean` and `Solution.lean`,
  in `comparator.json`; `formalization.yaml` description and scope updated (the minimality claim
  is among the compared claims). `#print axioms` of the four statements:
  `[propext, Classical.choice, Quot.sound]`.
* Paper (Diego's request): the introduction's list of examples adds `(3, 5)` (`f = 18`, order
  `3^16 · 5^540`) and `(5, 3)` (`f = 20`, order `5^14 · 3^1600`); the Lean guide lists four
  statements and the module `Minimal`.
* Diego approved the new `Challenge.lean` statement `OddIso.example_3_53_minimal` as written
  ("OK, approved", 2026-12-08).

## 2026-12-06 — claudeum: licence changed to MIT (Diego's request)

* `LICENSE` is now the MIT licence (was Apache-2.0), copyright 2026 Diego García-Lucas.
  `README.md`, `docs/AGENTS.md` and `lean/formalization.yaml` (`license: "MIT"`) updated.

## 2026-12-06 — claudeum: repository made public (Diego's request)

* Abstract opens with "This note is to announce that …" (Diego). Docs cleaned of references to
  other projects; git history kept as is (Diego's choice). `diegog-l/oddiso` made public.

## 2026-12-06 (morning) — claudeum: AI statement and Lean guide; statements checked

* Diego: the statements have now been checked by a human ("they are now"), so every sentence saying
  that no human has checked the paper or the statements is gone (abstract, statement on the use
  of AI, `formalization.yaml`: review status `author-verified`). The `Challenge.lean` open item
  is closed.
* Paper: the end of the paper is now a short "Statement on the use of AI" (who produced what;
  the question marks around the author's name refer to this) and a section "The Lean
  formalization" (versions, repository, how to build, the three statements and how they are
  modelled, `Solution.lean`, axioms, a section → module table). Diego: do not list the AI
  referees' corrections, the computer checks or the changes of route in the paper. The abstract
  now says that Theorem A has been formalized in Lean.
* README: `checks/` described without reference to the paper's (removed) list of checks.
* Statement on the use of AI (Diego's request): the question marks keep their reason, and the
  author declares not to have read the paper in full yet, intending to do so and to write a
  human account of this note as a paper for the arXiv.

## 2026-12-06 (early morning) — claudeum: Hertweck credit; Lean docstrings cleaned

* Paper: `GMdR22` is "the author, Margolis and del Río" in the introduction. More credit to
  Hertweck's Habilitationsschrift (Diego's request): semilocal counterexamples of order
  `2^20·17^28` and Example 4.1/Remark 4.2 as the origin of the scheme (introduction, "The
  construction", the remark after Proposition `prop:P`); the non-isomorphism criterion
  `prop:crit` is labelled "cf. [Her04, Lemma 16.14]" (`Q ⋊_τ P` is the twisted fibre product of
  `P` and `Q ⋊ P̄` over `P̄`). Diego: Hertweck did *not* "look beyond the prime 2"; do not say so.
* Lean (docstrings and comments only, code token-identical): milestone labels and stale paper
  numbering replaced by the current paper's numbering (subagent of claudeum); no mention of
  other projects in Lean files or `lakefile.toml` (claudeum). Full `lake build` green;
  `#print axioms` of the three Solution theorems: `[propext, Classical.choice, Quot.sound]`.

## 2026-12-06 (night, latest) — claudeum: introduction rewritten (Diego's request)

* Introduction: history and context. Higman's thesis (`Hig40`); Dade (`Dad71`) and Passman's
  two "glimmers of hope" (`Pas77`), the integral and the modular isomorphism problem; both
  answered negatively by groups of even order (Hertweck; García-Lucas–Margolis–del Río,
  `GMdR22`, Crelle 783 (2022)); the modular problem open for odd `p`, see Margolis's survey
  (`Mar22`, which also asks the odd-order integral question as Problem 2.10); why `2` is
  essential for Hertweck (normalizer problem, Krempa, Jackowski–Marciniak); the construction
  overview polished. References checked against Margolis's survey and the Annals abstract.
* Kourovka Notebook (21st issue, arXiv:1401.0300v51): no problem on the odd-order integral
  isomorphism problem found by text search (closest: 20.5, 20.6, 17.67); not cited.

## 2026-12-06 (night, later) — claudeum: paper and README updated at Diego's request

* Paper (`odd_iso_family.tex`, PDF rebuilt): the abstract no longer says "It uses neither
  reduced norms nor strong approximation" (Diego: meaningless). The introduction now explains why
  Hertweck's construction depends on the prime 2: its main ingredient is a subgroup with a
  non-inner automorphism that becomes inner in `ℤG` (a counterexample to the normalizer
  problem, as the abstract of Hertweck's Annals paper says); such automorphisms form an
  elementary abelian 2-group modulo inner ones (Krempa) and are inner when `G` has a normal
  Sylow 2-subgroup (Jackowski–Marciniak, J. Pure Appl. Algebra 44 (1987), 241–250, new
  reference `JM87`); so the normalizer problem has a positive answer in odd order. The
  statement on the use of AI now says what was formalized in Lean and checked (kernel-checked
  proofs, standard axioms only, changes of route, Remark `rem:bases` not formalized,
  statements compared with the paper by an AI session only).
* README: the formalization is described as complete.
* Repository stays private for now (Diego).

## 2026-12-06 (night) — claudeum: Theorem A proved; Palomar files

* **`lake build` (targets `OddIso`, `Challenge`, `Solution`) succeeds** (18382 jobs; the only
  `sorry` is in `Challenge.lean`, as required). `#print axioms` (scratch file importing
  `Solution`) for `OddIso.theorem_A`, `OddIso.odd_order_counterexample`,
  `OddIso.example_3_53`: `[propext, Classical.choice, Quot.sound]`.
* `GroupPF.lean` (subagent B of claudeum): `noFactorInN`, Step 3 of Prop. 8.2 (`B ≤ N` a
  direct factor of `P` is central, then trivial; uniform in `p`, no full Prop. 3.2(f)).
* `Main.lean` (claudeum), namespace `OddIso.Main`: `theorem_A_of` (installed `γ`,
  `QHyp p q`; groups `Y_i = Q(Deta) ⋊_{σ^i} P`), `theorem_A` (installs
  `γ = e + 1 + val_p(q-1)` via `Nat.padicValNat_def`, `pow_succ_multiplicity_not_dvd`),
  `odd_order_counterexample`, `example_3_53` (`f = orderOf (53 : ZMod 27) = 2` by `decide`).
* Palomar files (subagent A of claudeum): `lean/OddIso.lean` (root, imports `OddIso.Main`),
  `lean/Solution.lean` (the Challenge statements word for word), `lean/comparator.json`,
  `lean/formalization.yaml` (v0.4, validated against the schema; sources = the paper and its
  bibliography only). Import audit: all 41 files under `lean/OddIso/` are reached from
  `Main`, all have the module header, none exceeds 10 000 lines, no `sorry`/`axiom`/
  `native_decide`.
* Review of `Challenge.lean` against the paper (subagent A): faithful. Optional points for Diego:
  `odd_order_counterexample` could add `0 < a ∧ 0 < b`; the docstring of `example_3_53` says
  "smallest example", which the statement does not formalize (the paper's `rem:orders`).
* Open (Diego): OK on the `Challenge.lean` statements; make the repository public for Palomar
  (needs the full commit SHA); the paper's sentence "has not been formalized".

## 2026-12-06 (later) — claudeum: Theorem B, `D_i`, Prop. 8.2, Theorem 8.1

* `ThmB.lean` (subagent A of claudeum): `XY.thmB (E : Q2Data p act) (D : XY.DData p act) :
  Nonempty (ℤ[XG p act] ≃+* ℤ[YG p act])`, via `twistData` and `Y_eq_Yunits`. Builds;
  `#print axioms XY.thmB`: `[propext, Classical.choice, Quot.sound]`. Lean's `P` is the
  opposite group, so `β` uses `z₀^k E_k` where the paper has `z₀^{-k} E_k` (see docstrings).
* `IdemD.lean` (subagent B of claudeum): `XY.dData p act : XY.DData p act` for every `Q` and
  action (`D_i = E₁ i + ε_Q E₂ i`, hyperplanes of `M₁ = {δ_y = δ_w = 0}`, `M₂ = {δ_y = 0}`).
  Builds; axioms as above.
* `Indecomp.lean` (claudeum): Prop. 8.2 for `Q ⋊_τ P`, `Indecomp.indecomposable`, modulo
  Step 3 stated as `Indecomp.NoFactorInN p` (subagent B: `GroupPF.lean`, `noFactorInN`).
* `PBases.lean` rewritten: `Q2Data.comp` ((Q2′) for `act ∘ τ` when `ψ̄ ∘ τ = ψ̄`),
  `psiBar_sigmaBar_pow`, `ringEquiv_succ` (Theorem B for `act ∘ σ^j`), `ringEquiv_zero`,
  `noniso_add`, `group_bases_of` (Theorem 8.1). Builds.
* Next: `Main.lean` (written: `Main.theorem_A_of`, `Main.theorem_A`,
  `odd_order_counterexample`, `example_3_53`; waits for `GroupPF`); subagent A writes
  `OddIso.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` and an import audit.

## 2026-12-06 — claudeum: Theorem 7.7 for general `f`; (Q2′) for the explicit `Q`

* Compiling (single-module builds, no `sorry`): `Eps`, `GroupP`, `GroupP2`, `GroupP3`,
  `GroupZ`, `Models`, `XY`, `GroupQ`, `HomH`, `Kappa`, `Field`, all of `Adm/*`, `Twist/*`,
  `Grading`, `Hyper`, `Q2`, `DData`, `IdemE`. Not compiling (to be rewritten):
  `Main`, `PBases`; `Tools` unchecked.
* `Adm/Steps.step3`: `ρ(ā) = ā^{q^m}` with `m < f` and `f_U`, `f_M` `Fr^m`-semilinear.
* `Adm/Final`: Theorem 7.7 for general `f` (`Deta`, `admissible_Deta`, `noniso_Deta`), via
  `mapF` (coordinatewise `Fr^j`), `qAut` (`ρ_{q^j}`), `Field.not_dvd_p_mul`.
* `Q2.lean`: `psiP`, `P1`, `psiBar`, and the interface `Q2Data act` (hypothesis (Q2′) of
  Theorem B: idempotents `E_k`). `DData.lean`: the interface `XY.DData act` (Lemma 4.6, with
  the formula for `D' = 1 - Σ D_i`).
* `IdemE.lean` (character-free Lemma 6.5(c)): `q2Data D h hζ : Q2Data p (actQ D)` for every
  `D` with `ζ` primitive, and `q2Data_Deta h : Q2Data p (actQ (Adm.Deta h.ne h.odd))`. The
  `η_ω` are hyperplane idempotents of `M` and `U` (`Om D`, `etaQ`); stabilizers in `ker ψ̄`
  (`stabilizer_le_ker`) by `g^{p^τ} = ā^{n p^τ}` (`pow_tauP_eq`) acting as a scalar of order
  `p^{γ-τ}`; graded by `exists_orbit_grading_inv`.
* Subagents of claudeum, running: A — `ThmB.lean`, `XY.thmB (E : Q2Data p act)
  (D : XY.DData p act) : Nonempty (ℤ[XG p act] ≃+* ℤ[YG p act])`; B — `IdemD.lean`,
  `XY.dData : XY.DData p act` (for every `Q` and action).
* Next: rewrite `PBases` (Theorem B for `σ^j` by iterating with `act ∘ σ^j`; `Q2Data`
  transfers along `τ` with `ψ̄ ∘ τ = ψ̄`); Prop. 3.2(f) and Prop. 8.2 (indecomposability);
  `Main` (Theorem A with `Deta`); `Solution.lean`, `comparator.json`, `formalization.yaml`.

## 2026-12-05 (late) — claudeum: general `f`, handoff notes

* `docs/AGENTS.md`: instructions for agents taking over (rules, Windows build pitfalls, the
  mathematical route and the planned deviations).
* Mathlib cache: the first unpack was partial and `lake build` started recompiling Mathlib;
  fixed with `lake exe cache unpack!`. Two modules (`Mathlib.Algebra.Group.Support`,
  `Mathlib.AlgebraicTopology.ModelCategory.Bifibrant`) could not be overwritten while other
  Lean processes ran; being rebuilt individually.
* **Written, not yet compiled** (expect small errors):
  * `Field.lean`: now imports only `GroupP`; `k = 𝔽_q(ζ)` (`adjoin_zeta_eq_top`,
    `exists_aeval_zeta`), Frobenius conjugates (`exists_pow_q_of_minpoly`), `η` generator of
    `kˣ` (`eta`, `orderOf_eta`), the count `not_dvd_p_mul` of Theorem 7.7.
  * `Adm/SemiLin.lean` (new): `map_aeval_smul`, `aeval_pow_q_pow`, `semilin_of_zeta`,
    `semilin_of_zeta_sq`.
  * `GroupP2.zA_vA_mem_imC_sub`: refined Prop. 3.2(d).
  * `GroupP3.card_W₀`, `XY.card_XG`/`card_YG`/`index_N₁`: orders with general `γ`.
  * `Adm/Core.lean`: `phiEta`; `core` generalized to source/target `φ, φ'` supported on `J`.
  * `Adm/Explicit.lean`: `inner_of_inter` for any `φ` supported on `J`; new
    `pow_p_of_inter`; `false_of_inter_frob` removed.
* Subagents (spawned by claudeum, still running): A — `Twist/*` (§2, Theorem 2.1 for `j = 1`);
  B — `Grading.lean`, `Hyper.lean` (Lemma 4.2 and the hyperplane idempotents). Their files are
  committed as they are, work in progress.
* Next (claudeum): compile `GroupP` … `Kappa` with general `γ`; rewrite `Adm/Steps` (Step 3,
  general `f`) and `Adm/Final` (Theorem 7.7); then `θ`, `E_k`, `D_i`, Theorem B.

## 2026-12-05 — claudeum (main session): project set up

* Lean project `lean/` created: Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, library `OddIso`,
  Palomar layout (`Challenge.lean`,
  `Solution.lean`, `comparator.json`, `formalization.yaml` to come), `LICENSE` (Apache-2.0) at
  the root.
* `Challenge.lean` drafted: `theorem_A`, `odd_order_counterexample`, `example_3_53`.
* First modules (`lean/OddIso/`): `Tools`, `GroupP`, `GroupP2`, `GroupP3`,
  `GroupZ`, `Models`, `GroupQ`, `Field`, `HomH`, `XY`, `Kappa`, `PBases`, `Main`, `Adm/*`.
  `ε_L` facts moved to `Eps.lean`. The exponent `β` of `a` became the class parameter `γ`
  (`GammaP p`, `gammaP p`, with `e < γ`): `|P| = p^(11 + e + γ)` (`card_P`).
  Not yet compiling: the files after `GroupP` still use facts specific to `γ = e + 1` and
  `k = 𝔽_{q²}`; `PBases`, `Main` use a global route and will be rewritten.
