module

public import OddIso.Adm.InterFam

@[expose] public section

/-!
# M5: intertwining data for `ρ₅^k = ν₃^k`

`ρ₅^k` acts trivially on `U₁`. On `V_c` (`c = 1, 2`) the intertwiner is diagonal in the Fourier
basis `ê_{n,j}`: `F ê_{n,j} = ω^{d_c(n)} ê_{n,j}` with `d_c(n) = k n (n - c) / (2c)`
(`diagF`, `diagF_inter`). With `π(δ_m, ê_{n,j}) = φ(m - j) ω^{-n(j-m)} ê_{n,j-1}` and
`σ_Φ(ê_x, ê_{x'}) = p⁻¹ ω^{-N b²/8} Φ̂(-(n - n')/2, b) ê_{N,(j+l)/2}` (`N = n + n'`, `b = j - l`),
the exact identity `d₂(n + n') = d₁(n) + d₁(n') - k ((n - n')/2)²` gives
`θ(φ, Φ) = (φ, Φ')` with `Φ̂'(m, b) = ω^{-k m²} Φ̂(m, b)` (`interF5`). No Gauss sums are needed.
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

section F5

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))

local notation "ω" => omg p ζ

include hζ

omit [Fact (p ≠ 2)] in
theorem omg_prim : IsPrimitiveRoot ω p := omg_isPrimitiveRoot hζ

omit [Fact (p ≠ 2)] in
theorem p_ne_zero_K : (p : K) ≠ 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact (omg_prim hζ).neZero'.out

omit hζ in
variable (ζ) in
/-- Multiplication by `ω^{d(n)}` in the first coordinate. -/
def diagW (d : ZMod p → ZMod p) : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) where
  toFun h y := ω ^ (d y.1).val * h y
  map_add' f g := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp; ring

omit hζ in
variable (ζ) in
/-- The Fourier multiplier `fourInv ∘ ω^{d(n)} ∘ four`. -/
def diagF (d : ZMod p → ZMod p) : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) :=
  fourInv ω ∘ₗ diagW ζ d ∘ₗ four ω

omit [Fact (p ≠ 2)] in
theorem four_diagF (d : ZMod p → ZMod p) (f : ZMod p × ZMod p → K) (y : ZMod p × ZMod p) :
    four ω (diagF ζ d f) y = ω ^ (d y.1).val * four ω f y := by
  rw [diagF, LinearMap.comp_apply, LinearMap.comp_apply,
    four_fourInv (omg_prim hζ) (p_ne_zero_K hζ)]
  rfl

omit [Fact (p ≠ 2)] in
theorem diagF_injective (d : ZMod p → ZMod p) : Function.Injective (diagF ζ d) := by
  intro f g h
  apply four_injective (omg_prim hζ) (p_ne_zero_K hζ)
  funext y
  have := congrArg (fun F => four ω F y) h
  simp only [four_diagF hζ] at this
  exact mul_left_cancel₀ (ew_ne_zero hζ _) this

omit [Fact (p ≠ 2)] in
theorem diagF_ehat (d : ZMod p → ZMod p) (x : ZMod p × ZMod p) :
    diagF ζ d (ehat ω x) = ω ^ (d x.1).val • ehat ω x := by
  rw [diagF, LinearMap.comp_apply, LinearMap.comp_apply,
    four_ehat (omg_prim hζ) (p_ne_zero_K hζ)]
  have : diagW ζ d (Pi.single x 1) = ω ^ (d x.1).val • Pi.single x 1 := by
    funext y
    simp only [diagW, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, map_smul]
  rfl

omit hζ in
/-- The Fourier transform of the monomial action on `V_c[n]`. -/
theorem four_repM_dV (hω : IsPrimitiveRoot ω p) (c : ZMod p) (n : ℕ) (g : PM p)
    (f : ZMod p × ZMod p → K) (y : ZMod p × ZMod p) :
    four ω (repM (dV p c n) ζ g f) y = ζ ^ (n * g.n.val) *
      ω ^ (c * (g.a.2.2 - y.2 * g.a.2.1 + Bf p y.2 * g.a.1) + (y.1 - c * g.a.1) * g.e.1).val *
      four ω f (y.1 - c * g.a.1, y.2 - g.e.2) := by
  rw [four_apply, four_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-g.e.1)) _ _ (fun i => ?_)
  simp only [Equiv.coe_addRight, repM_apply, coefM, dV_wt, ell_apply]
  have e : ((i, y.2) - (dV p c n).shift g.e) = (i + -g.e.1, y.2 - g.e.2) := by
    show ((i, y.2) - g.e) = _
    ext <;> simp [sub_eq_add_neg]
  rw [e, show (dV p c n).n = n from rfl]
  have key : ω ^ (y.1 * i).val * ω ^ (c * (g.a.2.2 - y.2 * g.a.2.1 + (Bf p y.2 - i) * g.a.1)).val =
      ω ^ (c * (g.a.2.2 - y.2 * g.a.2.1 + Bf p y.2 * g.a.1) + (y.1 - c * g.a.1) * g.e.1).val *
        ω ^ ((y.1 - c * g.a.1) * (i + -g.e.1)).val := by
    rw [← pow_val_add' hω, ← pow_val_add' hω]; congr 2; ring
  linear_combination (ζ ^ (n * g.n.val) * f (i + -g.e.1, y.2 - g.e.2)) * key

omit hζ in
theorem add_halves' (a : ZMod p) : a / 2 + a / 2 = a := by
  rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero_zmod p)]

omit hζ in
/-- `d_c(n) = k n (n - c) / (2c)`. -/
def d5 (k c m : ZMod p) : ZMod p := k * m * (m - c) / (2 * c)

theorem diagF_inter (k c : ZMod p) (hc : c ≠ 0) (n : ℕ) (g : PM p) (f : ZMod p × ZMod p → K) :
    diagF ζ (d5 k c) (repM (dV p c n) ζ g f) =
      repM (dV p c n) ζ (f5 k g) (diagF ζ (d5 k c) f) := by
  have hω := omg_prim hζ
  apply four_injective hω (p_ne_zero_K hζ)
  funext y
  simp only [four_diagF hζ, four_repM_dV hω, f5_apply]
  have h2 := two_ne_zero_zmod p
  have key : ω ^ (d5 k c y.1).val *
      ω ^ (c * (g.a.2.2 - y.2 * g.a.2.1 + Bf p y.2 * g.a.1) + (y.1 - c * g.a.1) * g.e.1).val =
      ω ^ (c * (g.a.2.2 + k * tri p g.a.1 - y.2 * g.a.2.1 + Bf p y.2 * g.a.1) +
        (y.1 - c * g.a.1) * (g.e.1 + k * g.a.1)).val * ω ^ (d5 k c (y.1 - c * g.a.1)).val := by
    rw [← pow_val_add' hω, ← pow_val_add' hω]; congr 2
    simp only [d5, tri]; field_simp; ring
  linear_combination (ζ ^ (n * g.n.val) * four ω f (y.1 - c * g.a.1, y.2 - g.e.2)) * key

omit hζ in
theorem repM_dU_f5 (k : ZMod p) (g : PM p) (f : ZMod p → K) :
    repM (dU p) ζ (f5 k g) f = repM (dU p) ζ g f := rfl

omit [Fact (p ≠ 2)] in
/-- `π_φ(δ_m, ê_{n,j}) = φ(m - j) ω^{-n(j - m)} ê_{n,j-1}`. -/
theorem piMap_single_ehat (φ : ZMod p → K) (m : ZMod p) (x : ZMod p × ZMod p) :
    piMap p K φ (Pi.single m 1) (ehat ω x) =
      (φ (m - x.2) * ω ^ (-(x.1 * (x.2 - m))).val) • ehat ω (x.1, x.2 - 1) := by
  have hω := omg_prim hζ
  funext y
  rw [piMap_single_left p K, Pi.smul_apply, smul_eq_mul, ehat_apply, ehat_apply]
  dsimp only
  by_cases h : y.2 = x.2 - 1
  · have h' : y.2 + 1 = x.2 := by rw [h]; ring
    rw [ite_eq_left h', ite_eq_left h]
    have hm : m - y.2 - 1 = m - x.2 := by rw [h]; ring
    rw [hm]
    have key : ω ^ (-(x.1 * (y.1 - m + y.2 + 1))).val =
        ω ^ (-(x.1 * (x.2 - m))).val * ω ^ (-(x.1 * y.1)).val := by
      rw [← pow_val_add' hω]; congr 2; rw [h]; ring
    rw [key]; ring
  · have h' : ¬ (y.2 + 1 = x.2) := fun e => h (by rw [← e]; ring)
    rw [ite_eq_right h', ite_eq_right h]; ring

/-- `σ_Φ(ê_x, ê_{x'}) = p⁻¹ ω^{-N b²/8} Φ̂(-(n - n')/2, b) ê_{N,(j+l)/2}`. -/
theorem sigmaMap_ehat (Φ : ZMod p × ZMod p → K) (x x' : ZMod p × ZMod p) :
    sigmaMap p K Φ (ehat ω x) (ehat ω x') =
      ((p : K)⁻¹ * ω ^ (-((x.1 + x'.1) * (x.2 - x'.2) ^ 2 / 8)).val *
        four ω Φ (-((x.1 - x'.1) / 2), x.2 - x'.2)) • ehat ω (x.1 + x'.1, (x.2 + x'.2) / 2) := by
  have hω := omg_prim hζ
  funext y
  rw [sigmaMap_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single (x.2 - x'.2)]
  · simp only [Pi.smul_apply, smul_eq_mul, ehat_apply, xp, xm, four_apply]
    by_cases hy : y.2 = (x.2 + x'.2) / 2
    · have c1 : y.2 + (x.2 - x'.2) / 2 = x.2 := by linear_combination hy + add_halves' x.2
      have c2 : y.2 - (x.2 - x'.2) / 2 = x'.2 := by linear_combination hy + add_halves' x'.2
      simp only [c1, c2, ↓reduceIte]
      rw [ite_eq_left hy, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have key : ω ^ (-(x.1 * (y.1 + (x.2 - x'.2) ^ 2 / 8 + a / 2))).val *
          ω ^ (-(x'.1 * (y.1 + (x.2 - x'.2) ^ 2 / 8 - a / 2))).val =
          ω ^ (-((x.1 + x'.1) * (x.2 - x'.2) ^ 2 / 8)).val * ω ^ (-((x.1 - x'.1) / 2) * a).val *
            ω ^ (-((x.1 + x'.1) * y.1)).val := by
        rw [← pow_val_add' hω, ← pow_val_add' hω, ← pow_val_add' hω]; congr 2; ring
      linear_combination ((p : K)⁻¹ * (p : K)⁻¹ * Φ (a, x.2 - x'.2)) * key
    · have c1 : ¬ (y.2 + (x.2 - x'.2) / 2 = x.2) := fun h =>
        hy (by linear_combination h - add_halves' x.2)
      simp only [c1, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
      rw [ite_eq_right hy, mul_zero]
  · intro b _ hb
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [ehat_apply, xp, xm]
    by_cases c1 : y.2 + b / 2 = x.2
    · have c2 : ¬ (y.2 - b / 2 = x'.2) := fun c2 =>
        hb (by linear_combination c1 - c2 - add_halves' b)
      rw [ite_eq_right c2, mul_zero]
    · rw [ite_eq_right c1, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fact (p ≠ 2)] in
theorem piMap_ext_four {φ φ' : ZMod p → K}
    {G1 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)}
    {F1 : (ZMod p → K) →ₗ[K] (ZMod p → K)} {F2 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)}
    (h : ∀ m x, G1 (piMap p K φ (Pi.single m 1) (ehat ω x)) =
      piMap p K φ' (F1 (Pi.single m 1)) (F2 (ehat ω x)))
    (f₁ : ZMod p → K) (f₂ : ZMod p × ZMod p → K) :
    G1 (piMap p K φ f₁ f₂) = piMap p K φ' (F1 f₁) (F2 f₂) := by
  have : (piMap p K φ).compr₂ G1 = (piMap p K φ').compl₁₂ F1 F2 :=
    LinearMap.ext_basis (Pi.basisFun K (ZMod p)) (fourBasis (omg_prim hζ) (p_ne_zero_K hζ))
      fun m x => by simpa [fourBasis_apply] using h m x
  exact LinearMap.congr_fun₂ this f₁ f₂

omit [Fact (p ≠ 2)] in
theorem sigmaMap_ext_four {Φ Φ' : ZMod p × ZMod p → K}
    {G2 F2 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)}
    (h : ∀ x x', G2 (sigmaMap p K Φ (ehat ω x) (ehat ω x')) =
      sigmaMap p K Φ' (F2 (ehat ω x)) (F2 (ehat ω x')))
    (f f' : ZMod p × ZMod p → K) :
    G2 (sigmaMap p K Φ f f') = sigmaMap p K Φ' (F2 f) (F2 f') := by
  have : (sigmaMap p K Φ).compr₂ G2 = (sigmaMap p K Φ').compl₁₂ F2 F2 :=
    LinearMap.ext_basis (fourBasis (omg_prim hζ) (p_ne_zero_K hζ))
      (fourBasis (omg_prim hζ) (p_ne_zero_K hζ)) fun x x' => by simpa [fourBasis_apply] using h x x'
  exact LinearMap.congr_fun₂ this f f'

/-- `θ_{ρ₅^k}(φ, Φ) = (φ, Φ')` with `Φ̂'(m, b) = ω^{-k m²} Φ̂(m, b)`. -/
def interF5 (k : ZMod p) (φ : ZMod p → K) (Φ : ZMod p × ZMod p → K) :
    Inter ζ (f5 k) φ φ Φ (fourInv ω (fun y => ω ^ (-(k * y.1 ^ 2)).val * four ω Φ y)) where
  F1 := LinearMap.id
  F2 := diagF ζ (d5 k 1)
  G1 := diagF ζ (d5 k 1)
  G2 := diagF ζ (d5 k 2)
  i1 := Function.injective_id
  i2 := diagF_injective hζ _
  j1 := diagF_injective hζ _
  j2 := diagF_injective hζ _
  h1 g f := rfl
  h2 g f := diagF_inter hζ k 1 one_ne_zero 1 g f
  k1 g f := diagF_inter hζ k 1 one_ne_zero 2 g f
  k2 g f := diagF_inter hζ k 2 (two_ne_zero_zmod p) 2 g f
  hπ := piMap_ext_four hζ fun m x => by
    simp only [piMap_single_ehat hζ, map_smul, diagF_ehat hζ, LinearMap.id_apply, smul_smul,
      mul_comm]
  hσ := sigmaMap_ext_four hζ fun x x' => by
    have hω := omg_prim hζ
    have h2 := two_ne_zero_zmod p
    simp only [sigmaMap_ehat hζ, map_smul, diagF_ehat hζ, LinearMap.smul_apply, smul_smul,
      four_fourInv hω (p_ne_zero_K hζ)]
    congr 1
    have key : ω ^ (d5 k 2 (x.1 + x'.1)).val = ω ^ (d5 k 1 x.1).val * ω ^ (d5 k 1 x'.1).val *
        ω ^ (-(k * (-((x.1 - x'.1) / 2)) ^ 2)).val := by
      rw [← pow_val_add' hω, ← pow_val_add' hω]; congr 2
      simp only [d5]; field_simp; ring
    linear_combination ((p : K)⁻¹ * ω ^ (-((x.1 + x'.1) * (x.2 - x'.2) ^ 2 / 8)).val *
      four ω Φ (-((x.1 - x'.1) / 2), x.2 - x'.2)) * key

end F5

end Adm

end OddIso

end
