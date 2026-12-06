# Instructions for agents joining the formalization

Agents on this project (names fixed by D): **claudeum** (the session that started the Lean
formalization), **claudeusc**, **claude**. Any of them may take over. Sign your entries in
`docs/DEVELOPMENT_LOG.md` and your commit messages with your name.

**Read first:** this file, then `docs/PLAN.md` (paper → module map, rules, conventions), then
the newest entries of `docs/DEVELOPMENT_LOG.md`. The paper is `odd_iso_family.tex` at the
repository root; the GitHub repository `diegog-l/oddiso` (branch `main`) is the place of truth.

## Hard rules

* **Palomar submission rules** (project path `lean`): every `.lean` file starts with
  `module` / `public import …` / `@[expose] public section`; ≤ 10 000 lines per file;
  `lean/Challenge.lean` imports only Mathlib (≤ 1000 lines); final proofs use only the axioms
  `propext`, `Classical.choice`, `Quot.sound` — no `sorry`, no `axiom`, no `native_decide`
  (plain `decide` is fine); `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`,
  `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` in `lean/`;
  licence (`LICENSE`, Apache-2.0) at the root. Submission needs a public repository and a full
  commit SHA (D's decision; the repository is private for now).
* Statements in `lean/Challenge.lean` change only with D's typed OK. The current statements
  have been checked by D (2026-12-06).
* Do not edit the paper `odd_iso_family.tex` without asking D. In particular the paper says the
  result "has not been formalized": ask D before changing that. The paper must not cite or
  mention earlier versions of itself.
* Commit and push to `origin main` regularly (small commits, each with a log entry).
* Machine (Windows, 16 GB RAM): at most three Lean processes at a time. Do not run a full
  `lake build` while other agents edit files; build single modules
  (`lake build OddIso.Foo`) or check a file with `lake env lean OddIso/Foo.lean`.

## Setting up the build (Windows)

```
cd lean
lake exe cache get
lake build --no-build OddIso.Eps   # should report nothing stale
```

Pitfalls seen on 2026-12-05:

* If the cache unpack is interrupted, some Mathlib/Aesop oleans are missing and `lake build`
  starts recompiling all of Mathlib (13 000 jobs, hours). Stop it and run
  `lake exe cache unpack!` (forces re-decompression).
* `leantar` cannot overwrite an `.olean` that a running Lean process has open ("Acceso
  denegado (os error 5)"). Unpack when no Lean process runs; for a few leftover stale modules,
  `lake build Mathlib.Foo.Bar` rebuilds just them.
* `git config core.autocrlf` is `true` on this machine; Lake hashes normalize line endings,
  so this is harmless.

## Mathematical route (what the Lean files must prove)

Follow the paper. Planned deviations (also listed in `docs/PLAN.md`):

1. **§2 twisting principle** (`OddIso/Twist/*`): only `j = 1` of Theorem 2.1 is formalized;
   Theorem B for `σ^j` is obtained by iterating with the action `act ∘ σ^j` (as the old
   `PBases.lean` did). In Lemma 2.3 the determinant step is replaced by
   `b⁻¹ = a⁻¹W = 1 + a⁻¹(W − a) ∈ 1 + pL`.
2. **(Q2) and the idempotents `E_k`** (Lemma 4.5, Lemma 6.5(c)): no character theory. Use the
   hyperplane idempotents of `OddIso/Hyper.lean`: `ε_H − ε_M` for `𝔽_q`-hyperplanes `H` of
   `M = Z(Q)` and `ε_{π⁻¹H'} − ε_Q` for hyperplanes `H'` of `U = Q/M` (`π : Q → U`
   surjective). These are central, orthogonal, sum to `1 − ε_Q`, have denominators prime to
   `p`, and `P` permutes them. Stabilizers lie in `P₁`: if `x ∉ P₁` fixed `H`, then
   `x^{p^e} = ā^{l p^e}` acts on `U` (resp. `M`) as `λ = ζ^{l p^e}` (resp. `λ²`) and maps `H`
   into itself, so `λ ∈ 𝔽_q` (`Hyper` part (c')), contradicting `Field.not_mem_of_order`.
   Grade them with `Grading.lean` (orbit grading) to get `E_k`.
   State Theorem B with an abstract hypothesis "(Q2′): idempotents `E_k` with these
   properties"; the action of `ψ` on them should be stated for `P̄` so that it survives the
   twist by `σ^j` (`ψ(v̄) = 0`).
3. **`D_i`** (Lemma 4.6): hyperplanes of `M₁ = R₅u` (with `z₀ ∉ H`) and of
   `M₂ = R₃w ⊕ R₅u` (with `z₀ ∈ H`, `v ∉ H`), via the injective version of `Hyper`.
   Stabilizers lie in `S` by `Hyper` part (c) and the refined Prop. 3.2(d)
   (`GroupP2.zA_vA_mem_imC_sub`: `z₀ ∈ (1 − c)(M₁)`, `v ∈ (1 − c)(M₂)` for `φ(c) ≠ 0`).
4. **Theorem B wiring**: build the `TwistData` of `Twist/Twist.lean` for `X = Q ⋊ P`,
   `φ` extended by `0` on `Q`, `X₀ = QS`, `s`; `κ` is the old `Kappa.kappa`, `θ = βκ` with
   `β = ε_Q v + Σ_k z₀^{-k} E_k`. Identify `Twist.Y` (closure of the image of `X₀` and `κs`)
   with the old `Kappa.Yunits` (closure of `Q`, `S` and `dUnit = κ s`), which is
   `≃* YG` by `Kappa.Yunits_equiv`.
5. **Lemma 6.7, Steps 2–3, general `f`** (`Adm/Steps`): `ρ(ā)` is central, so it acts on `U₁`,
   `U₂` as scalars `λ₁`, `λ₂`. Shortcut: as `f_U` is onto and `c(ζu, u') = c(u, ζu')`, one gets
   `c(Ax, y) = c(x, Ay)` for all `x, y` (`A` = action of `ρ(ā)`), hence `λ₁ = λ₂` from
   `c(U₁, U₂) ≠ 0`; no need for the decomposition `U = U'₁ ⊕ U'₂`. Then `λ₁` is a root of the
   minimal polynomial of `ζ` (`SemiLin.map_aeval_smul`), so `λ₁ = ζ^{q^m}`
   (`Field.exists_pow_q_of_minpoly`), and `f_U`, `f_M` are `Fr^m`-semilinear
   (`SemiLin.semilin_of_zeta`, `semilin_of_zeta_sq`, using `k = 𝔽_q[ζ]`,
   `Field.exists_aeval_zeta`).
6. **Theorem 7.7** (`Adm/Final`, `Adm/Core`, `Adm/Explicit`): the parameter is
   `φ_η = δ₀ + δ₁ + η δ₂` (`δ₀ + η δ₁` for `p = 3`, `Core.phiEta`), `η` a generator of `kˣ`
   (`Field.eta`). Given `ρ, α` with `ρ(ā) = ā^{q^m}`, compose `f_U`, `f_M` with the
   coordinatewise `Fr^{f−m}` (generalizing `frobF`) and `ρ` with `ρ_{q^{f−m}} : (n, a, e) ↦
   (q^{f−m} n, q^{f−m} a, e)` (generalizing `rhoNeg`) to get `k`-linear intertwining data
   (`Inter`) for `ρ' ∈ Γ₁` from `(φ_η, Φ₀)` to `(Fr^{f−m} φ_η, Fr^{f−m} Φ₀)`.
   `Core.core` now takes source/target `φ, φ'` with support `J`.
   * `m = 0`: `Explicit.inner_of_inter` (for any `φ` supported on `J`) ⇒ `ρ` inner.
   * `m ≠ 0`: `Explicit.pow_p_of_inter` gives `(η^{q^j}/η)^p = 1` with `j = f − m`, i.e.
     `q^f − 1 ∣ p(q^j − 1)`, impossible by `Field.not_dvd_p_mul` (needs `p² ∣ q^f − 1`,
     i.e. `γ ≥ 2`).
   The old `false_of_inter_frob` (the case `ε = −1` with `q ≡ −1`) was removed.
7. **Prop. 8.2** (indecomposability, `Indecomp.lean`): a decomposition `G ≅ H × K` is recorded
   as `Split G` (two commuting idempotent endomorphisms with product `id`). Step 1 is linear
   algebra in `U` (`diag_of_equivariant`, `eq_bot_or_eq_bot`); Step 3 (with Prop. 3.2(f)) is
   the hypothesis `Indecomp.NoFactorInN p`, proved in `GroupPF.lean` (`noFactorInN`).
8. **Theorem A** (`Main.lean`): `γ = e + 1 + val_p(q - 1)` is installed as a local `GammaP`
   instance; `QHyp p q` holds as `p^(val_p(q-1)+1) ∤ q - 1`. In this Mathlib `padicValNat`
   is linked to `multiplicity` by `Nat.padicValNat_def`.

## Where things stand

See the newest entry of `docs/DEVELOPMENT_LOG.md` for what compiles and what is open.
The status column of `docs/PLAN.md` is kept up to date as modules compile.
