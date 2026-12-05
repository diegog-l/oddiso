module

public import OddIso.Adm.Inter

@[expose] public section

/-!
# M5: monomial intertwiners for `ρ₁, ρ₂, ρ₃, ρ₄, ρ₆` (Proposition 5.4)

`monoB w π` maps `δ_x ↦ w(x) δ_{π x}`. With `w = ω^W`, the criteria `monoB_inter_dU`,
`monoB_inter_dV` reduce intertwining to an identity of exponents in `𝔽_p`, and
`piMap_monoB`, `sigmaMap_monoB` reduce the `θ`-identities to identities of indices and
exponents. The families (`ω = ζ^{p^{β-1}}`, `C(j) = binom(j+2, 3)`):

| | `F₁` | `F₂, G₁, G₂` on `V_c[n]` | `φ'` | `Φ'` |
|---|---|---|---|---|
| `tw1 k` | `u_m ↦ u_{m+k}` | `e_{ij} ↦ e_{i+δ,j}`, `cδ = nk` | `φ(x-k)` | `Φ` |
| `tw2 k` | `ω^{km}` | `ω^{nkj}` | `ω^{-kx-2k} φ` | `Φ` |
| `tw3 k` | `1` | `ω^{cki}` | `ω^{kx} φ` | `ω^{-kb²/4} Φ` |
| `f4 k` | `1` | `e_{ij} ↦ e_{i+kj+B(k), j+k}` | `φ(x+k)` | `Φ(a-kb, b)` |
| `f6 k` | `ω^{-kB(m)}` | `ω^{k(-i(cj+n)+cC(j))}` | `ω^{k tri(x)} φ` | `ω^{kab/2} Φ` |
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### Monomial maps given on the basis -/

section MonoB

variable {K : Type} [Field K] {ι : Type} [DecidableEq ι]

/-- `monoB w π` maps `δ_x` to `w(x) δ_{π x}`. -/
def monoB (w : ι → K) (π : ι ≃ ι) : (ι → K) →ₗ[K] (ι → K) :=
  monoL (fun y => w (π.symm y)) π.symm

omit [DecidableEq ι] in
theorem monoB_apply (w : ι → K) (π : ι ≃ ι) (f : ι → K) (y : ι) :
    monoB w π f y = w (π.symm y) * f (π.symm y) := rfl

theorem monoB_single (w : ι → K) (π : ι ≃ ι) (x : ι) :
    monoB w π (Pi.single x 1) = w x • Pi.single (π x) 1 := by
  rw [monoB, monoL_single]; simp

omit [DecidableEq ι] in
theorem monoB_injective {w : ι → K} (hw : ∀ x, w x ≠ 0) (π : ι ≃ ι) :
    Function.Injective (monoB w π) :=
  monoL_injective (fun _ => hw _) _

end MonoB

/-! ### Roots of unity -/

section Omega

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))
include hζ

omit [Fact (p ≠ 2)] in
theorem ew_add (a b : ZMod p) :
    omg p ζ ^ (a + b).val = omg p ζ ^ a.val * omg p ζ ^ b.val :=
  pow_val_add' (omg_isPrimitiveRoot hζ) a b

omit [Fact (p ≠ 2)] in
theorem ew_ne_zero (a : ZMod p) : omg p ζ ^ a.val ≠ 0 :=
  pow_ne_zero _ ((omg_isPrimitiveRoot hζ).ne_zero hp.out.ne_zero)

omit [Fact (p ≠ 2)] in
theorem ew_pow_nat (n : ℕ) (a : ZMod p) :
    (omg p ζ ^ a.val) ^ n = omg p ζ ^ ((n : ZMod p) * a).val := by
  have hw : omg p ζ ^ p = 1 := (omg_isPrimitiveRoot hζ).pow_eq_one
  rw [← pow_mul, pow_eq_pow_mod _ hw, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm]

omit [Fact (p ≠ 2)] in
theorem zeta_nmul_add (n : ℕ) (x : ZMod (p ^ gammaP p)) (h : ZMod p) :
    ζ ^ (n * (x + zEmb h).val) = ζ ^ (n * x.val) * omg p ζ ^ ((n : ZMod p) * h).val := by
  have : NeZero (p ^ gammaP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [mul_comm, pow_mul, pow_val_add hζ.pow_eq_one, pow_zEmb hζ.pow_eq_one, mul_pow,
    ← pow_mul, mul_comm x.val]
  congr 1
  exact ew_pow_nat hζ n h

end Omega

/-! ### Criteria -/

section Criteria

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))
include hζ

/-- Intertwining criterion on `V_c[n]` for `monoB ω^W π` along a map `E` with
`(E g).n = g.n + zEmb (N g)`. -/
theorem monoB_inter_dV (c : ZMod p) (n : ℕ) (E : PM p → PM p) (N : PM p → ZMod p)
    (hEn : ∀ g, (E g).n = g.n + zEmb (N g)) (W : ZMod p × ZMod p → ZMod p)
    (π : ZMod p × ZMod p ≃ ZMod p × ZMod p) (hπ : ∀ g x, π (x - g.e) = π x - (E g).e)
    (hW : ∀ g x, W x + c * ell p x g.a =
      (n : ZMod p) * N g + c * ell p (π x) (E g).a + W (x - g.e))
    (g : PM p) (f : ZMod p × ZMod p → K) :
    monoB (fun x => omg p ζ ^ (W x).val) π (repM (dV p c n) ζ g f) =
      repM (dV p c n) ζ (E g) (monoB (fun x => omg p ζ ^ (W x).val) π f) := by
  funext y
  obtain ⟨x, rfl⟩ := π.surjective y
  simp only [monoB_apply, repM_apply, coefM, dV_wt, dV_shift, Equiv.symm_apply_apply,
    show (dV p c n).n = n from rfl]
  have e1 : π.symm (π x - (E g).e) = x - g.e := by rw [← hπ, Equiv.symm_apply_apply]
  rw [e1, hEn, zeta_nmul_add hζ]
  have key : omg p ζ ^ (W x).val * omg p ζ ^ (c * ell p x g.a).val =
      omg p ζ ^ ((n : ZMod p) * N g).val * omg p ζ ^ (c * ell p (π x) (E g).a).val *
        omg p ζ ^ (W (x - g.e)).val := by
    rw [← ew_add hζ, ← ew_add hζ, ← ew_add hζ, hW]
  linear_combination (ζ ^ (n * g.n.val) * f (x - g.e)) * key

omit [Fact (p ≠ 2)] in
/-- Intertwining criterion on `U₁`. -/
theorem monoB_inter_dU (E : PM p → PM p) (N : PM p → ZMod p)
    (hEn : ∀ g, (E g).n = g.n + zEmb (N g)) (W : ZMod p → ZMod p) (π : ZMod p ≃ ZMod p)
    (hπ : ∀ g x, π (x - g.e.2) = π x - (E g).e.2)
    (hW : ∀ g x, W x + (g.a.2.1 - x * g.a.1) =
      N g + ((E g).a.2.1 - π x * (E g).a.1) + W (x - g.e.2))
    (g : PM p) (f : ZMod p → K) :
    monoB (fun x => omg p ζ ^ (W x).val) π (repM (dU p) ζ g f) =
      repM (dU p) ζ (E g) (monoB (fun x => omg p ζ ^ (W x).val) π f) := by
  funext y
  obtain ⟨x, rfl⟩ := π.surjective y
  simp only [monoB_apply, repM_apply, coefM, dU_wt, dU_shift, Equiv.symm_apply_apply,
    show (dU p).n = 1 from rfl]
  have e1 : π.symm (π x - (E g).e.2) = x - g.e.2 := by rw [← hπ, Equiv.symm_apply_apply]
  rw [e1, hEn, zeta_nmul_add hζ]
  simp only [Nat.cast_one, one_mul]
  have key : omg p ζ ^ (W x).val * omg p ζ ^ (g.a.2.1 - x * g.a.1).val =
      omg p ζ ^ (N g).val * omg p ζ ^ ((E g).a.2.1 - π x * (E g).a.1).val *
        omg p ζ ^ (W (x - g.e.2)).val := by
    rw [← ew_add hζ, ← ew_add hζ, ← ew_add hζ, hW]
  linear_combination (ζ ^ g.n.val * f (x - g.e.2)) * key

omit hζ [Fact (p ≠ 2)] in
theorem piMap_single' (φ : ZMod p → K) (m : ZMod p) (x : ZMod p × ZMod p) :
    piMap p K φ (Pi.single m 1) (Pi.single x 1) =
      φ (m - x.2) • Pi.single (x.1 + m - x.2, x.2 - 1) 1 :=
  piMap_single_single p K φ m x.1 x.2

omit [Fact (p ≠ 2)] in
/-- The `θ`-identity on `H₁` for monomial maps. -/
theorem piMap_monoB (φ : ZMod p → K) (P τ W1 : ZMod p → ZMod p) (π1 : ZMod p ≃ ZMod p)
    (W2 WG : ZMod p × ZMod p → ZMod p) (π2 πG : ZMod p × ZMod p ≃ ZMod p × ZMod p)
    (hidx : ∀ m x, πG (x.1 + m - x.2, x.2 - 1) =
      ((π2 x).1 + π1 m - (π2 x).2, (π2 x).2 - 1))
    (hτ : ∀ m x, τ (π1 m - (π2 x).2) = m - x.2)
    (hW : ∀ m x, WG (x.1 + m - x.2, x.2 - 1) = W1 m + W2 x + P (π1 m - (π2 x).2))
    (f₁ : ZMod p → K) (f₂ : ZMod p × ZMod p → K) :
    monoB (fun x => omg p ζ ^ (WG x).val) πG (piMap p K φ f₁ f₂) =
      piMap p K (fun x => omg p ζ ^ (P x).val * φ (τ x))
        (monoB (fun x => omg p ζ ^ (W1 x).val) π1 f₁)
        (monoB (fun x => omg p ζ ^ (W2 x).val) π2 f₂) := by
  refine piMap_ext (fun m x => ?_) f₁ f₂
  rw [piMap_single', map_smul, monoB_single, monoB_single, monoB_single, LinearMap.map_smul₂,
    map_smul, piMap_single', hidx, hτ, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [hW, ew_add hζ, ew_add hζ]
  ring

/-- The `θ`-identity on `H₂` for monomial maps. -/
theorem sigmaMap_monoB (Φ : ZMod p × ZMod p → K) (P : ZMod p × ZMod p → ZMod p)
    (τ : ZMod p × ZMod p → ZMod p × ZMod p) (W2 WG : ZMod p × ZMod p → ZMod p)
    (π2 πG : ZMod p × ZMod p ≃ ZMod p × ZMod p)
    (hidx : ∀ u v, πG ((u.1 + v.1) / 2 - (u.2 - v.2) ^ 2 / 8, (u.2 + v.2) / 2) =
      (((π2 u).1 + (π2 v).1) / 2 - ((π2 u).2 - (π2 v).2) ^ 2 / 8, ((π2 u).2 + (π2 v).2) / 2))
    (hτ : ∀ u v, τ (π2 u - π2 v) = u - v)
    (hW : ∀ u v, WG ((u.1 + v.1) / 2 - (u.2 - v.2) ^ 2 / 8, (u.2 + v.2) / 2) =
      W2 u + W2 v + P (π2 u - π2 v))
    (f f' : ZMod p × ZMod p → K) :
    monoB (fun x => omg p ζ ^ (WG x).val) πG (sigmaMap p K Φ f f') =
      sigmaMap p K (fun ab => omg p ζ ^ (P ab).val * Φ (τ ab))
        (monoB (fun x => omg p ζ ^ (W2 x).val) π2 f)
        (monoB (fun x => omg p ζ ^ (W2 x).val) π2 f') := by
  refine sigmaMap_ext (fun u v => ?_) f f'
  rw [sigmaMap_single, map_smul, monoB_single, monoB_single, monoB_single, LinearMap.map_smul₂,
    map_smul, sigmaMap_single, hidx, hτ, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [hW, ew_add hζ, ew_add hζ]
  ring

end Criteria

end Adm

end OddIso

end
