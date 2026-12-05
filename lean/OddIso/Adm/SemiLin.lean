module

public import OddIso.Field

@[expose] public section

/-!
# Semilinear maps over `k = 𝔽_q[ζ]` (used in Lemma 6.7, Steps 2–3)

Let `V`, `W` be `k`-modules, `k = 𝔽_{q^f}` (`kF p q`).

* `addHom_algebraMap_smul`: an additive map is `𝔽_q`-linear.
* `map_aeval_smul`: if `f (ζ • v) = λ • f v` for all `v`, then `f (g(ζ) • v) = g(λ) • f v` for
  every `g ∈ 𝔽_q[X]`.
* `aeval_pow_q_pow`: `g(ζ^(q^m)) = g(ζ)^(q^m)` for `g ∈ 𝔽_q[X]` (Frobenius fixes `𝔽_q`).
* `semilin_of_zeta`: if `f (ζ • v) = ζ^(q^m) • f v`, then `f` is `Fr^m`-semilinear:
  `f (x • v) = x^(q^m) • f v` (as `k = 𝔽_q[ζ]`, `exists_aeval_zeta`).
* `semilin_of_zeta_sq`: the same from `f (ζ² • v) = (ζ²)^(q^m) • f v` (`ζ` has odd order).
-/

noncomputable section

namespace OddIso

namespace Adm

section Generic

variable {q : ℕ} [hq : Fact q.Prime] {K V W : Type} [Field K] [Algebra (ZMod q) K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Additive maps between `K`-modules are `𝔽_q`-linear. -/
theorem addHom_algebraMap_smul (f : V →+ W) (d : ZMod q) (v : V) :
    f (algebraMap (ZMod q) K d • v) = algebraMap (ZMod q) K d • f v := by
  rw [← ZMod.natCast_zmod_val d, map_natCast, Nat.cast_smul_eq_nsmul, map_nsmul,
    Nat.cast_smul_eq_nsmul]

theorem map_pow_smul (f : V →+ W) {ζ lam : K} (hf : ∀ v, f (ζ • v) = lam • f v) (n : ℕ)
    (v : V) : f (ζ ^ n • v) = lam ^ n • f v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ih, hf, pow_succ, mul_smul]

/-- If `f (ζ • v) = λ • f v`, then `f (g(ζ) • v) = g(λ) • f v` for `g ∈ 𝔽_q[X]`. -/
theorem map_aeval_smul (f : V →+ W) {ζ lam : K} (hf : ∀ v, f (ζ • v) = lam • f v)
    (g : Polynomial (ZMod q)) (v : V) :
    f (Polynomial.aeval ζ g • v) = Polynomial.aeval lam g • f v := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, add_smul, map_add, hg, hh, map_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_smul, mul_smul,
      addHom_algebraMap_smul, map_pow_smul f hf]

variable [CharP K q]

theorem algebraMap_pow_q_pow (d : ZMod q) (m : ℕ) :
    (algebraMap (ZMod q) K d) ^ q ^ m = algebraMap (ZMod q) K d := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, ← map_pow, ZMod.pow_card]

/-- `g(ζ^(q^m)) = g(ζ)^(q^m)` for `g ∈ 𝔽_q[X]`. -/
theorem aeval_pow_q_pow (ζ : K) (m : ℕ) (g : Polynomial (ZMod q)) :
    Polynomial.aeval (ζ ^ q ^ m) g = (Polynomial.aeval ζ g) ^ q ^ m := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, map_add, hg, hh, add_pow_char_pow]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_pow, algebraMap_pow_q_pow,
      pow_right_comm]

end Generic

section Zeta

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] {q : ℕ} [hq : Fact q.Prime]
  {V W : Type} [AddCommGroup V] [Module (kF p q) V] [AddCommGroup W] [Module (kF p q) W]

/-- If `f (ζ • v) = ζ^(q^m) • f v`, then `f` is `Fr^m`-semilinear. -/
theorem semilin_of_zeta (hpq : p ≠ q) (f : V →+ W) (m : ℕ)
    (hf : ∀ v, f (zeta p q hpq • v) = zeta p q hpq ^ q ^ m • f v) (x : kF p q) (v : V) :
    f (x • v) = x ^ q ^ m • f v := by
  obtain ⟨g, rfl⟩ := exists_aeval_zeta hpq x
  rw [map_aeval_smul f hf, aeval_pow_q_pow]

/-- `ζ = (ζ²)^((p^γ + 1)/2)`. -/
theorem zeta_eq_sq_pow (hp2 : p ≠ 2) (hpq : p ≠ q) :
    ∃ n : ℕ, (zeta p q hpq ^ 2) ^ n = zeta p q hpq := by
  have hodd : Odd (p ^ gammaP p) := (hp.out.odd_of_ne_two hp2).pow
  obtain ⟨m, hm⟩ := hodd
  refine ⟨m + 1, ?_⟩
  rw [← pow_mul, show 2 * (m + 1) = p ^ gammaP p + 1 by omega, pow_succ,
    (zeta_prim hpq).pow_eq_one, one_mul]

/-- If `f (ζ² • v) = (ζ²)^(q^m) • f v`, then `f` is `Fr^m`-semilinear. -/
theorem semilin_of_zeta_sq (hp2 : p ≠ 2) (hpq : p ≠ q) (f : V →+ W) (m : ℕ)
    (hf : ∀ v, f (zeta p q hpq ^ 2 • v) = (zeta p q hpq ^ 2) ^ q ^ m • f v) (x : kF p q)
    (v : V) : f (x • v) = x ^ q ^ m • f v := by
  apply semilin_of_zeta hpq f m _ x v
  intro w
  obtain ⟨n, hn⟩ := zeta_eq_sq_pow hp2 hpq
  rw [← hn, map_pow_smul f hf, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (q ^ m)]

end Zeta

end Adm

end OddIso

end
