module

public import OddIso.GroupQ

@[expose] public section

/-!
# Lemma 4.3 (`lem:H`): the multiplicity spaces `H₁`, `H₂`

* `H1_classify`: every `P`-equivariant bilinear map `U₁ × U₂ → T₁` is `π_φ` for some
  `φ : 𝔽_p → k` (`φ(x) = B(u_x, e_{00})_{(x, -1)}`); `φ` is unique (`piMap_inj`).
* `H2_classify`: every `P`-equivariant alternating bilinear map `U₂ × U₂ → T₂` is `σ_Φ` for an
  odd `Φ`; `Φ` is unique (`sigmaMap_inj`).

Not formalized (Reviews E, F of M3; M5 turned out not to need them, it uses Schur's lemma for
the monomial modules, `Adm/Schur`): absolute irreducibility of `U`, `V_c`; the
decompositions `U₁ ⊗ U₂ ≅ T₁^p`, `∧²U₂ ≅ T₂^((p²-1)/2)` (only their consequence, the
classification of `H₁`, `H₂`, is proved; the converse halves are `piMap_equivariant`,
`sigmaMap_equivariant`). Equivariance is under `P`; it is the same as under `P̄` because the
representations factor through `P̄` (`N_le_ker_monoRep`).

As in the paper, the proof compares `A₀`-weights (`wt_add_of_ne_zero`: a non-zero coefficient
forces the weights to add up) and uses the translations by `s̄`, `t̄` (`B_shift`).
Bilinear maps `U₁ × U₂ → T` stand for the paper's maps `U₁ ⊗ U₂ → T` and `∧²U₂ → T`.
-/

noncomputable section

namespace OddIso

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {K : Type} [Field K] {ζ : K}

/-! ### Special elements of `P` -/

variable (p) in
/-- An element `ofA (0, 0, γ)` of `A₀` with coordinates `wco γ = a`. -/
def aElt (a : ZMod p × ZMod p × ZMod p) : P p :=
  ofA p (0, 0, Ideal.Quotient.mk _ (Polynomial.C a.1 + Polynomial.C a.2.1 * X + Polynomial.C a.2.2 * X ^ 2))

theorem wco_aElt (a : ZMod p × ZMod p × ZMod p) :
    wco p (Multiplicative.toAdd (aElt p a).left).2.2 = a := by
  change wco p (Ideal.Quotient.mk _ _) = a
  rw [wco_mk]
  simp [coeff_X, coeff_C, coeff_X_pow]

theorem eC_aElt (a : ZMod p × ZMod p × ZMod p) : eC p (aElt p a).right = 0 := by
  simp [eC, aElt, ofA]

variable (p) in
/-- An element `s^i t^j` of `C` (as an element of `P`) with `eC = (i, j)`. -/
def eElt (e : ZMod p × ZMod p) : P p :=
  ofC p (Multiplicative.ofAdd (0, e.1, ((e.2.val : ℕ) : ZMod (p ^ tauP p))))

theorem eC_eElt (e : ZMod p × ZMod p) : eC p (eElt p e).right = e := by
  simp only [eC, eElt, ofC, SemidirectProduct.right_inr, toAdd_ofAdd, map_natCast,
    ZMod.natCast_zmod_val]

/-! ### Equivariant bilinear maps between monomial modules -/

section Generic

variable {ι₁ ι₂ ι₃ : Type} [AddCommGroup ι₁] [AddCommGroup ι₂] [AddCommGroup ι₃]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

theorem monoRep_single {ι : Type} [AddCommGroup ι] [DecidableEq ι] (hζ : ζ ^ p ^ gammaP p = 1)
    (D : MonoData p ι) (g : P p) (x : ι) :
    monoRep D hζ g (Pi.single x 1) = monoCoef D ζ g (x + D.shift (eC p g.right)) •
      Pi.single (x + D.shift (eC p g.right)) 1 := by
  ext y
  rw [monoRep_apply]
  by_cases h : y = x + D.shift (eC p g.right)
  · subst h; simp
  · have h' : y - D.shift (eC p g.right) ≠ x := fun h' => h (by rw [← h', sub_add_cancel])
    simp [h, h']

omit [Fact (p ≠ 2)] in
theorem pow_val_inj {n : ℕ} [NeZero n] {ξ : K} (hξ : IsPrimitiveRoot ξ n) {x y : ZMod n}
    (h : ξ ^ x.val = ξ ^ y.val) : x = y := by
  have hn : ξ ^ n = 1 := hξ.pow_eq_one
  have h0 : ξ ^ y.val ≠ 0 := pow_ne_zero _ (hξ.ne_zero (NeZero.ne n))
  have e : ξ ^ x.val = ξ ^ (x - y).val * ξ ^ y.val := by
    rw [← pow_val_add hn, sub_add_cancel]
  rw [h] at e
  have : ξ ^ (x - y).val = 1 := mul_right_cancel₀ h0 (e.symm.trans (one_mul _).symm)
  rw [pow_val_eq_one_iff hξ, sub_eq_zero] at this
  exact this

variable (D₁ : MonoData p ι₁) (D₂ : MonoData p ι₂) (D₃ : MonoData p ι₃)

/-- Equivariance of a bilinear map `B : V₁ × V₂ → V₃` under `P`. -/
def IsEquivariant (hζ : ζ ^ p ^ gammaP p = 1)
    (B : (ι₁ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₃ → K)) : Prop :=
  ∀ g : P p, ∀ f₁ f₂, B (monoRep D₁ hζ g f₁) (monoRep D₂ hζ g f₂) = monoRep D₃ hζ g (B f₁ f₂)

variable {D₁ D₂ D₃}

omit [DecidableEq ι₃] in
/-- A non-zero coefficient forces the `A₀`-weights to add up. -/
theorem wt_add_of_ne_zero (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))
    {B : (ι₁ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₃ → K)} (hB : IsEquivariant D₁ D₂ D₃ hζ.pow_eq_one B)
    {x₁ : ι₁} {x₂ : ι₂} {x₃ : ι₃} (hne : B (Pi.single x₁ 1) (Pi.single x₂ 1) x₃ ≠ 0)
    (a : ZMod p × ZMod p × ZMod p) : D₃.wt x₃ a = D₁.wt x₁ a + D₂.wt x₂ a := by
  have hω := omg_isPrimitiveRoot hζ
  have h := congrArg (fun f => f x₃) (hB (aElt p a) (Pi.single x₁ 1) (Pi.single x₂ 1))
  simp only [monoRep_single, eC_aElt, map_zero, add_zero, map_smul, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, monoRep_apply, sub_zero] at h
  have hc : ∀ {ι : Type} [AddCommGroup ι] (D : MonoData p ι) (x : ι),
      monoCoef D ζ (aElt p a) x = omg p ζ ^ (D.wt x a).val := by
    intro ι _ D x
    rw [monoCoef, wco_aElt]
    have : (Multiplicative.toAdd (aElt p a).right).1 = 0 := rfl
    rw [this, ZMod.val_zero, mul_zero, pow_zero, one_mul]
  rw [hc, hc, hc] at h
  have h' : omg p ζ ^ (D₁.wt x₁ a).val * omg p ζ ^ (D₂.wt x₂ a).val =
      omg p ζ ^ (D₃.wt x₃ a).val :=
    mul_right_cancel₀ hne (by linear_combination h)
  rw [← pow_val_add (omg_pow_p p hζ.pow_eq_one)] at h'
  exact (pow_val_inj hω h').symm

omit [DecidableEq ι₃] in
/-- Translation invariance of the coefficients of an equivariant bilinear map. -/
theorem B_shift (hζ : ζ ^ p ^ gammaP p = 1)
    {B : (ι₁ → K) →ₗ[K] (ι₂ → K) →ₗ[K] (ι₃ → K)} (hB : IsEquivariant D₁ D₂ D₃ hζ B)
    (e : ZMod p × ZMod p) (x₁ : ι₁) (x₂ : ι₂) (x₃ : ι₃) :
    B (Pi.single (x₁ + D₁.shift e) 1) (Pi.single (x₂ + D₂.shift e) 1) (x₃ + D₃.shift e) =
      B (Pi.single x₁ 1) (Pi.single x₂ 1) x₃ := by
  have h := congrArg (fun f => f (x₃ + D₃.shift e)) (hB (eElt p e) (Pi.single x₁ 1) (Pi.single x₂ 1))
  have hc : ∀ {ι : Type} [AddCommGroup ι] (D : MonoData p ι) (x : ι),
      monoCoef D ζ (eElt p e) x = 1 := by
    intro ι _ D x
    simp [monoCoef, eElt, ofC]
  simp only [monoRep_single, eC_eElt, hc, one_smul, monoRep_apply, one_mul,
    add_sub_cancel_right] at h
  exact h

end Generic

/-! ### Lemma 4.3: `H₁ = {π_φ}` -/

section H1

/-- Two bilinear maps on coordinate spaces agree if they agree on pairs of basis vectors. -/
theorem bilin_ext_single {ι₁ ι₂ W : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] [AddCommGroup W] [Module K W] {B B' : (ι₁ → K) →ₗ[K] (ι₂ → K) →ₗ[K] W}
    (h : ∀ x₁ x₂, B (Pi.single x₁ 1) (Pi.single x₂ 1) = B' (Pi.single x₁ 1) (Pi.single x₂ 1)) :
    B = B' := by
  refine LinearMap.pi_ext' fun x₁ => LinearMap.ext_ring ?_
  refine LinearMap.pi_ext' fun x₂ => LinearMap.ext_ring ?_
  simpa using h x₁ x₂

theorem Bf_sub_one (j : ZMod p) : Bf p j - Bf p (j - 1) = j := by
  have h := Bf_succ (p := p) (j - 1)
  rw [sub_add_cancel] at h
  rw [h]; ring

/-- Lemma 4.3, first half: every equivariant bilinear map `U₁ × U₂ → T₁` is `π_φ`. -/
theorem H1_classify (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))
    (B : (ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K))
    (hB : IsEquivariant (dU p) (dV p 1 1) (dV p 1 2) hζ.pow_eq_one B) :
    B = piMap p K (fun x => B (Pi.single x 1) (Pi.single (0, 0) 1) (x, -1)) := by
  refine bilin_ext_single fun m ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [piMap_single_single]
  ext y
  by_cases hy : y = (i + m - j, j - 1)
  · subst hy
    have h := B_shift hζ.pow_eq_one hB (i, j) (m - j) ((0 : ZMod p), (0 : ZMod p)) (m - j, -1)
    have e1 : m - j + (dU p).shift (i, j) = m := by
      show m - j + j = m; ring
    have e2 : ((0 : ZMod p), (0 : ZMod p)) + (dV p 1 1).shift (i, j) = (i, j) := by
      show ((0 : ZMod p), (0 : ZMod p)) + (i, j) = (i, j); simp
    have e3 : (m - j, (-1 : ZMod p)) + (dV p 1 2).shift (i, j) = (i + m - j, j - 1) := by
      show (m - j, (-1 : ZMod p)) + (i, j) = (i + m - j, j - 1)
      exact Prod.ext (by simp; ring) (by simp; ring)
    rw [e1, e2, e3] at h
    simp [h]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hy, smul_zero]
    by_contra hne
    apply hy
    have w1 := wt_add_of_ne_zero hζ hB hne (0, 1, 0)
    have w0 := wt_add_of_ne_zero hζ hB hne (1, 0, 0)
    simp only [dU_wt, dV_wt, ell_apply, one_mul] at w1 w0
    simp only [mul_zero, sub_zero, zero_sub, mul_one, add_zero, zero_add, sub_self] at w1 w0
    have hy2 : y.2 = j - 1 := by linear_combination -w1
    have hB' := Bf_sub_one (p := p) j
    rw [hy2] at w0
    exact Prod.ext (by simp only; linear_combination -w0 - hB') hy2

end H1

/-! ### Lemma 4.3: `H₂ = {σ_Φ}` -/

section H2

omit [Fact (p ≠ 2)] in
theorem xp_zero_add (y ab : ZMod p × ZMod p) : xp p 0 ab + y = xp p y ab := by
  simp only [xp, Prod.fst_zero, Prod.snd_zero]
  exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

omit [Fact (p ≠ 2)] in
theorem xm_zero_add (y ab : ZMod p × ZMod p) : xm p 0 ab + y = xm p y ab := by
  simp only [xm, Prod.fst_zero, Prod.snd_zero]
  exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

/-- If the weights of `e_x ⊗ e_{x'}` and `e'_y` agree, then `(x, x') = (xp y ab, xm y ab)`
with `ab = x - x'`. -/
theorem eq_xp_xm_of_wt {x x' y : ZMod p × ZMod p}
    (h : ∀ a, 2 * ell p y a = 1 * ell p x a + 1 * ell p x' a) :
    x = xp p y (x - x') ∧ x' = xm p y (x - x') := by
  have two := two_ne_zero_zmod p
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero two two) two
  have w1 := h (0, 1, 0)
  have w0 := h (1, 0, 0)
  simp only [ell_apply, one_mul, mul_zero, zero_sub, mul_one, add_zero, zero_add,
    sub_self] at w1 w0
  obtain ⟨x1, x2⟩ := x
  obtain ⟨x1', x2'⟩ := x'
  obtain ⟨y1, y2⟩ := y
  simp only at w1 w0
  have hy2 : y2 = (x2 + x2') / 2 := by field_simp; linear_combination -w1
  subst hy2
  simp only [Bf] at w0
  simp only [xp, xm, Prod.mk_sub_mk]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only <;> field_simp <;> field_simp at w0
  · linear_combination 2 * w0
  · ring
  · linear_combination 2 * w0
  · ring

/-- Lemma 4.3, second half: every equivariant alternating bilinear map `U₂ × U₂ → T₂` is
`σ_Φ` for an odd `Φ`. -/
theorem H2_classify (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))
    (B : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K))
    (hB : IsEquivariant (dV p 1 1) (dV p 1 1) (dV p 2 2) hζ.pow_eq_one B)
    (halt : ∀ f, B f f = 0) :
    ∃ Φ : ZMod p × ZMod p → K, (∀ ab, Φ (-ab) = -Φ ab) ∧ B = sigmaMap p K Φ := by
  set Φ : ZMod p × ZMod p → K := fun ab => B (Pi.single (xp p 0 ab) 1) (Pi.single (xm p 0 ab) 1) 0
  have hshift : ∀ y ab, B (Pi.single (xp p y ab) 1) (Pi.single (xm p y ab) 1) y = Φ ab := by
    intro y ab
    have h := B_shift hζ.pow_eq_one hB y (xp p 0 ab) (xm p 0 ab) 0
    simp only [show ∀ c n, (dV p c n).shift y = y from fun _ _ => rfl, xp_zero_add, xm_zero_add,
      zero_add] at h
    exact h
  refine ⟨Φ, fun ab => ?_, ?_⟩
  · simp only [Φ, xp_neg, xm_neg]
    rw [alt_swap halt]; rfl
  · refine bilin_ext_single fun x x' => ?_
    ext y
    by_cases hc : x = xp p y (x - x') ∧ x' = xm p y (x - x')
    · obtain ⟨h1, h2⟩ := hc
      generalize x - x' = ab at h1 h2
      subst h1 h2
      rw [hshift, sigmaMap_single_single, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]
    · have hB0 : B (Pi.single x 1) (Pi.single x' 1) y = 0 := by
        by_contra hne
        exact hc (eq_xp_xm_of_wt fun a => by
          have := wt_add_of_ne_zero hζ hB hne a
          simpa only [dV_wt] using this)
      rw [hB0, sigmaMap_apply]
      symm
      refine Finset.sum_eq_zero fun ab _ => ?_
      by_cases h1 : xp p y ab = x
      · by_cases h2 : xm p y ab = x'
        · exfalso; apply hc
          have hab : x - x' = ab := by rw [← h1, ← h2, xp_sub_xm]
          rw [hab]; exact ⟨h1.symm, h2.symm⟩
        · simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]

end H2

/-! ### Uniqueness: `φ ↦ π_φ` and `Φ ↦ σ_Φ` are injective -/

omit [Fact (p ≠ 2)] in
/-- `π_φ` determines `φ`: `π_φ(u_x ⊗ e_{00})_{(x,-1)} = φ(x)`. With `H1_classify` this gives
`H₁ = {π_φ} ≅ k^p`. -/
theorem piMap_inj {φ φ' : ZMod p → K} (h : piMap p K φ = piMap p K φ') : φ = φ' := by
  funext x
  have := congrArg (fun B => B (Pi.single x 1) (Pi.single ((0 : ZMod p), (0 : ZMod p)) 1)
    (0 + x - 0, 0 - 1)) h
  simpa [piMap_single_single] using this

/-- `σ_Φ` determines `Φ`: `σ_Φ(e_{xp 0 ab} ∧ e_{xm 0 ab})_0 = Φ(ab)`. -/
theorem sigmaMap_inj {Φ Φ' : ZMod p × ZMod p → K} (h : sigmaMap p K Φ = sigmaMap p K Φ') :
    Φ = Φ' := by
  funext ab
  have := congrArg (fun B => B (Pi.single (xp p 0 ab) 1) (Pi.single (xm p 0 ab) 1) 0) h
  simp only [sigmaMap_single_single] at this
  simpa using this

end OddIso

end
