# Development log

Newest entries at the top. Each entry: date, who, what was done, what is open.
Agents joining the project: read `docs/PLAN.md` first, then the latest entries here.

## Open items

* `Challenge.lean` statements: draft, **awaiting D's OK**.
* Everything in the "Status" column of `docs/PLAN.md` that is not "done".

## 2026-12-05 — Claude (main session): project set up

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
