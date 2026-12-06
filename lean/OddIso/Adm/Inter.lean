module

public import OddIso.Adm.Fourier

@[expose] public section

/-!
# Intertwiners and the action `θ`

A substitute for Proposition 7.1 (`prop:action`) and Proposition 7.3 (`prop:six`).

`Inter ζ ρ φ φ' Φ Φ'` packages injective `K`-linear maps
`F₁ : U₁ → U₁`, `F₂ : U₂ → U₂`, `G₁ : T₁ → T₁`, `G₂ : T₂ → T₂` with `F(g·u) = ρ(g)·F(u)` (and
the same for `G`), such that `G₁ ∘ π_φ = π_{φ'} ∘ (F₁ ⊗ F₂)` and
`G₂ ∘ σ_Φ = σ_{Φ'} ∘ (F₂ ∧ F₂)`. So `θ_ρ` maps `(π_φ, σ_Φ)` to `(π_{φ'}, σ_{Φ'})` (up to the
choice of `F, G`). These compose (`Inter.comp`).

This file: the framework, inner automorphisms (`θ = id`), and monomial maps `monoL`.
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### Monomial linear maps -/

section MonoL

variable {K : Type} [Field K] {ι : Type} [DecidableEq ι]

/-- `(monoL w σ f)(y) = w(y) f(σ y)`; it maps `δ_x` to `w(σ⁻¹ x) δ_{σ⁻¹ x}`. -/
def monoL (w : ι → K) (σ : ι ≃ ι) : (ι → K) →ₗ[K] (ι → K) where
  toFun f y := w y * f (σ y)
  map_add' f g := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp; ring

omit [DecidableEq ι] in
theorem monoL_apply (w : ι → K) (σ : ι ≃ ι) (f : ι → K) (y : ι) :
    monoL w σ f y = w y * f (σ y) := rfl

theorem monoL_single (w : ι → K) (σ : ι ≃ ι) (x : ι) :
    monoL w σ (Pi.single x 1) = w (σ.symm x) • Pi.single (σ.symm x) 1 := by
  funext y
  simp only [monoL_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, Equiv.eq_symm_apply]
  by_cases h : σ y = x
  · subst h; simp
  · simp [h]

omit [DecidableEq ι] in
theorem monoL_injective {w : ι → K} (hw : ∀ y, w y ≠ 0) (σ : ι ≃ ι) :
    Function.Injective (monoL w σ) := by
  intro f g h
  funext z
  have := congrFun h (σ.symm z)
  simp only [monoL_apply, Equiv.apply_symm_apply] at this
  exact mul_left_cancel₀ (hw _) this

end MonoL

/-! ### Facts about `repM` -/

section RepR

variable {K : Type} [Field K] {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι) {ζ : K}
  (hζ : ζ ^ p ^ gammaP p = 1)

/-- The monomial representation `repM` as a `Representation`. -/
def repR : Representation K (PM p) (ι → K) := (monoRepBar Dm hζ).comp (eqPM p).symm.toMonoidHom

theorem repR_apply (g : PM p) (f : ι → K) : repR Dm hζ g f = repM Dm ζ g f :=
  monoRepBar_eqPM Dm hζ g f

end RepR

section RepM

variable {K : Type} [Field K] {ζ : K} (hζ1 : ζ ^ p ^ gammaP p = 1)
  {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι)

include hζ1

theorem repM_mul (g h : PM p) (f : ι → K) :
    repM Dm ζ (g * h) f = repM Dm ζ g (repM Dm ζ h f) := by
  rw [← repR_apply Dm hζ1, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, repR_apply,
    repR_apply]

theorem repM_one (f : ι → K) : repM Dm ζ 1 f = f := by
  rw [← repR_apply Dm hζ1, map_one]
  rfl

theorem repM_inv_repM (g : PM p) (f : ι → K) : repM Dm ζ g⁻¹ (repM Dm ζ g f) = f := by
  rw [← repM_mul hζ1, inv_mul_cancel, repM_one hζ1]

theorem piMap_repM (φ : ZMod p → K) (g : PM p) (f₁ : ZMod p → K) (f₂ : ZMod p × ZMod p → K) :
    piMap p K φ (repM (dU p) ζ g f₁) (repM (dV p 1 1) ζ g f₂) =
      repM (dV p 1 2) ζ g (piMap p K φ f₁ f₂) := by
  obtain ⟨x, rfl⟩ := toPM_surjective p g
  simp only [← monoRepBar_eqPM _ hζ1, eqPM_symm_toPM, monoRepBar_mk, piMap_equivariant]

theorem sigmaMap_repM (Φ : ZMod p × ZMod p → K) (g : PM p) (f f' : ZMod p × ZMod p → K) :
    sigmaMap p K Φ (repM (dV p 1 1) ζ g f) (repM (dV p 1 1) ζ g f') =
      repM (dV p 2 2) ζ g (sigmaMap p K Φ f f') := by
  obtain ⟨x, rfl⟩ := toPM_surjective p g
  simp only [← monoRepBar_eqPM _ hζ1, eqPM_symm_toPM, monoRepBar_mk, sigmaMap_equivariant]

end RepM

/-! ### Intertwining data -/

section Pairs

variable {K : Type} [Field K] (ζ : K)

/-- Intertwiners `U_j → U_j^ρ`, `T_i → T_i^ρ` carrying `(π_φ, σ_Φ)` to `(π_{φ'}, σ_{Φ'})`. -/
structure Inter (ρ : PM p ≃* PM p) (φ φ' : ZMod p → K) (Φ Φ' : ZMod p × ZMod p → K) where
  F1 : (ZMod p → K) →ₗ[K] (ZMod p → K)
  F2 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)
  G1 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)
  G2 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)
  i1 : Function.Injective F1
  i2 : Function.Injective F2
  j1 : Function.Injective G1
  j2 : Function.Injective G2
  h1 : ∀ g f, F1 (repM (dU p) ζ g f) = repM (dU p) ζ (ρ g) (F1 f)
  h2 : ∀ g f, F2 (repM (dV p 1 1) ζ g f) = repM (dV p 1 1) ζ (ρ g) (F2 f)
  k1 : ∀ g f, G1 (repM (dV p 1 2) ζ g f) = repM (dV p 1 2) ζ (ρ g) (G1 f)
  k2 : ∀ g f, G2 (repM (dV p 2 2) ζ g f) = repM (dV p 2 2) ζ (ρ g) (G2 f)
  hπ : ∀ f₁ f₂, G1 (piMap p K φ f₁ f₂) = piMap p K φ' (F1 f₁) (F2 f₂)
  hσ : ∀ f f', G2 (sigmaMap p K Φ f f') = sigmaMap p K Φ' (F2 f) (F2 f')

variable {ζ}

/-- Composition of intertwining data. -/
def Inter.comp {ρ ρ' : PM p ≃* PM p} {φ φ' φ'' : ZMod p → K} {Φ Φ' Φ'' : ZMod p × ZMod p → K}
    (A : Inter ζ ρ φ φ' Φ Φ') (B : Inter ζ ρ' φ' φ'' Φ' Φ'') :
    Inter ζ (ρ.trans ρ') φ φ'' Φ Φ'' where
  F1 := B.F1 ∘ₗ A.F1
  F2 := B.F2 ∘ₗ A.F2
  G1 := B.G1 ∘ₗ A.G1
  G2 := B.G2 ∘ₗ A.G2
  i1 := B.i1.comp A.i1
  i2 := B.i2.comp A.i2
  j1 := B.j1.comp A.j1
  j2 := B.j2.comp A.j2
  h1 g f := by simp only [LinearMap.comp_apply, A.h1, B.h1, MulEquiv.trans_apply]
  h2 g f := by simp only [LinearMap.comp_apply, A.h2, B.h2, MulEquiv.trans_apply]
  k1 g f := by simp only [LinearMap.comp_apply, A.k1, B.k1, MulEquiv.trans_apply]
  k2 g f := by simp only [LinearMap.comp_apply, A.k2, B.k2, MulEquiv.trans_apply]
  hπ f₁ f₂ := by simp only [LinearMap.comp_apply, A.hπ, B.hπ]
  hσ f f' := by simp only [LinearMap.comp_apply, A.hσ, B.hσ]

/-- Transport along an equality of automorphisms. -/
def Inter.cast {ρ ρ' : PM p ≃* PM p} (h : ρ = ρ') {φ φ' : ZMod p → K}
    {Φ Φ' : ZMod p × ZMod p → K} (A : Inter ζ ρ φ φ' Φ Φ') : Inter ζ ρ' φ φ' Φ Φ' := h ▸ A

/-- Transport along equalities of the target parameters. -/
def Inter.castT {ρ : PM p ≃* PM p} {φ φ' ψ' : ZMod p → K} {Φ Φ' Ψ' : ZMod p × ZMod p → K}
    (hφ : φ' = ψ') (hΦ : Φ' = Ψ') (A : Inter ζ ρ φ φ' Φ Φ') : Inter ζ ρ φ ψ' Φ Ψ' := hφ ▸ hΦ ▸ A

variable (hζ1 : ζ ^ p ^ gammaP p = 1)

/-- An inner automorphism: the intertwiners are the action of `g`, and `θ = id`. -/
def interConj (g : PM p) (φ : ZMod p → K) (Φ : ZMod p × ZMod p → K) :
    Inter ζ (MulAut.conj g) φ φ Φ Φ where
  F1 := repR (dU p) hζ1 g
  F2 := repR (dV p 1 1) hζ1 g
  G1 := repR (dV p 1 2) hζ1 g
  G2 := repR (dV p 2 2) hζ1 g
  i1 f f' h := by
    simp only [repR_apply] at h
    rw [← repM_inv_repM hζ1 _ g f, h, repM_inv_repM hζ1]
  i2 f f' h := by
    simp only [repR_apply] at h
    rw [← repM_inv_repM hζ1 _ g f, h, repM_inv_repM hζ1]
  j1 f f' h := by
    simp only [repR_apply] at h
    rw [← repM_inv_repM hζ1 _ g f, h, repM_inv_repM hζ1]
  j2 f f' h := by
    simp only [repR_apply] at h
    rw [← repM_inv_repM hζ1 _ g f, h, repM_inv_repM hζ1]
  h1 x f := by
    simp only [repR_apply, MulAut.conj_apply, ← repM_mul hζ1]; group
  h2 x f := by
    simp only [repR_apply, MulAut.conj_apply, ← repM_mul hζ1]; group
  k1 x f := by
    simp only [repR_apply, MulAut.conj_apply, ← repM_mul hζ1]; group
  k2 x f := by
    simp only [repR_apply, MulAut.conj_apply, ← repM_mul hζ1]; group
  hπ f₁ f₂ := by simp only [repR_apply, piMap_repM hζ1]
  hσ f f' := by simp only [repR_apply, sigmaMap_repM hζ1]

end Pairs

/-! ### Bilinear maps on basis vectors -/

section Basis

variable {K : Type} [Field K]

omit [Fact (p ≠ 2)] in
theorem piMap_ext {φ φ' : ZMod p → K} {G1 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)}
    {F1 : (ZMod p → K) →ₗ[K] (ZMod p → K)} {F2 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)}
    (h : ∀ m x, G1 (piMap p K φ (Pi.single m 1) (Pi.single x 1)) =
      piMap p K φ' (F1 (Pi.single m 1)) (F2 (Pi.single x 1)))
    (f₁ : ZMod p → K) (f₂ : ZMod p × ZMod p → K) :
    G1 (piMap p K φ f₁ f₂) = piMap p K φ' (F1 f₁) (F2 f₂) := by
  have : (piMap p K φ).compr₂ G1 = (piMap p K φ').compl₁₂ F1 F2 :=
    LinearMap.ext_basis (Pi.basisFun K (ZMod p)) (Pi.basisFun K (ZMod p × ZMod p))
      fun m x => by simpa using h m x
  exact LinearMap.congr_fun₂ this f₁ f₂

omit [Fact (p ≠ 2)] in
theorem sigmaMap_ext {Φ Φ' : ZMod p × ZMod p → K}
    {G2 F2 : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K)}
    (h : ∀ x x', G2 (sigmaMap p K Φ (Pi.single x 1) (Pi.single x' 1)) =
      sigmaMap p K Φ' (F2 (Pi.single x 1)) (F2 (Pi.single x' 1)))
    (f f' : ZMod p × ZMod p → K) :
    G2 (sigmaMap p K Φ f f') = sigmaMap p K Φ' (F2 f) (F2 f') := by
  have : (sigmaMap p K Φ).compr₂ G2 = (sigmaMap p K Φ').compl₁₂ F2 F2 :=
    LinearMap.ext_basis (Pi.basisFun K (ZMod p × ZMod p)) (Pi.basisFun K (ZMod p × ZMod p))
      fun x x' => by simpa using h x x'
  exact LinearMap.congr_fun₂ this f f'

theorem exists_xp_xm (u v : ZMod p × ZMod p) :
    ∃ y ab, xp p y ab = u ∧ xm p y ab = v := by
  have h2 := two_ne_zero_zmod p
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  refine ⟨((u.1 + v.1) / 2 - (u.2 - v.2) ^ 2 / 8, (u.2 + v.2) / 2), u - v, ?_, ?_⟩
  · simp only [xp, Prod.fst_sub, Prod.snd_sub]
    exact Prod.ext (by simp only; field_simp; ring) (by simp only; field_simp; ring)
  · simp only [xm, Prod.fst_sub, Prod.snd_sub]
    exact Prod.ext (by simp only; field_simp; ring) (by simp only; field_simp; ring)

/-- `σ_Φ(δ_u, δ_v)`, for any `u, v`. -/
theorem sigmaMap_single (Φ : ZMod p × ZMod p → K) (u v : ZMod p × ZMod p) :
    sigmaMap p K Φ (Pi.single u 1) (Pi.single v 1) =
      Φ (u - v) • Pi.single ((u.1 + v.1) / 2 - (u.2 - v.2) ^ 2 / 8, (u.2 + v.2) / 2) 1 := by
  obtain ⟨y, ab, rfl, rfl⟩ := exists_xp_xm (p := p) u v
  rw [sigmaMap_single_single, xp_sub_xm]
  congr 2
  have h2 := two_ne_zero_zmod p
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  simp only [xp, xm]
  exact Prod.ext (by simp only; field_simp; ring) (by simp only; field_simp; ring)

end Basis

end Adm

end OddIso

end
