# Development log

Newest entries at the top. Each entry: date, who, what was done, what is open.
Agents joining the project: read `docs/AGENTS.md` first, then `docs/PLAN.md`, then the latest
entries here. Agents: claudeum, claudeusc, claude (sign your entries).

## Open items

* `Challenge.lean` statements: draft, **awaiting D's OK**.
* Everything in the "Status" column of `docs/PLAN.md` that is not "done".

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

* Lean project `lean/` created: Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (same pin as
  `diegog-l/odd-iso-family-lean`), library `OddIso`, Palomar layout (`Challenge.lean`,
  `Solution.lean`, `comparator.json`, `formalization.yaml` to come), `LICENSE` (Apache-2.0) at
  the root.
* `Challenge.lean` drafted: `theorem_A`, `odd_order_counterexample`, `example_3_53`.
* Ported from the old project (`lean/OddIso/`): `Tools`, `GroupP`, `GroupP2`, `GroupP3`,
  `GroupZ`, `Models`, `GroupQ`, `Field`, `HomH`, `XY`, `Kappa`, `PBases`, `Main`, `Adm/*`.
  `ε_L` facts moved to `Eps.lean`. The exponent `β` of `a` became the class parameter `γ`
  (`GammaP p`, `gammaP p`, with `e < γ`): `|P| = p^(11 + e + γ)` (`card_P`).
  Not yet compiling: the files after `GroupP` still use facts specific to `γ = e + 1` and
  `k = 𝔽_{q²}`; `PBases`, `Main` import the old global route and will be rewritten.
