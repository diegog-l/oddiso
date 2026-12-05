module

public import OddIso.Adm.InterF5

@[expose] public section

/-!
# M5: Schur's lemma for the monomial modules

A `K`-linear endomorphism of a monomial module that commutes with `PM` is a scalar, provided the
`A₀`-weights of the basis vectors are pairwise distinct and the shifts act transitively
(`schur`). This holds for `U₁ = dU`, `U₂ = dV 1 1`, `T₁ = dV 1 2`, `T₂ = dV 2 2`.

Consequently, intertwining data for the identity automorphism carry `(φ, Φ)` to a pair
proportional to it (`prop_of_inter_refl`).
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

section Schur

variable {K : Type} [Field K] {ζ : K} {ι : Type} [AddCommGroup ι] [DecidableEq ι]
  (Dm : MonoData p ι)

local notation "ω" => omg p ζ

omit [Fact (p ≠ 2)] in
theorem repM_inA_single (a : ZMod p × ZMod p × ZMod p) (y : ι) :
    repM Dm ζ (inA a) (Pi.single y 1) = ω ^ (Dm.wt y a).val • Pi.single y 1 := by
  funext z
  simp only [repM_apply, coefM, inA, map_zero, sub_zero, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

omit [Fact (p ≠ 2)] in
theorem repM_inE_single (e : ZMod p × ZMod p) (y : ι) :
    repM Dm ζ (inE e) (Pi.single y 1) = Pi.single (y + Dm.shift e) 1 := by
  funext z
  simp only [repM_apply, coefM, inE, map_zero, Pi.single_apply, sub_eq_iff_eq_add]
  simp

variable {Dm} [Fintype ι] (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))

include hζ in
omit [Fact (p ≠ 2)] in
/-- Schur's lemma for a monomial module with distinct weights and transitive shifts. -/
theorem schur (F : (ι → K) →ₗ[K] (ι → K)) (hF : ∀ g f, F (repM Dm ζ g f) = repM Dm ζ g (F f))
    (hw : ∀ y z, y ≠ z → ∃ a, Dm.wt y a ≠ Dm.wt z a) (hs : ∀ y z, ∃ e, z = y + Dm.shift e) :
    ∃ c : K, F = c • LinearMap.id := by
  have hω := omg_isPrimitiveRoot hζ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : ∀ y z, z ≠ y → F (Pi.single y 1) z = 0 := by
    intro y z hzy
    obtain ⟨a, ha⟩ := hw y z (Ne.symm hzy)
    have key := congrFun (hF (inA a) (Pi.single y 1)) z
    rw [repM_inA_single, map_smul] at key
    simp only [Pi.smul_apply, smul_eq_mul, repM_apply, coefM, inA, map_zero, sub_zero] at key
    have hne : ω ^ (Dm.wt y a).val ≠ ω ^ (Dm.wt z a).val := fun h => ha (pow_val_inj hω h)
    have : (ω ^ (Dm.wt y a).val - ω ^ (Dm.wt z a).val) * F (Pi.single y 1) z = 0 := by
      simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul] at key
      linear_combination key
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h2 : ∀ y, F (Pi.single y 1) y = F (Pi.single 0 1) 0 := by
    intro y
    obtain ⟨e, he⟩ := hs 0 y
    have key := congrFun (hF (inE e) (Pi.single 0 1)) y
    rw [repM_inE_single, ← he] at key
    rw [key]
    simp only [repM_apply, coefM, inE, map_zero, ZMod.val_zero, mul_zero, pow_zero, one_mul]
    rw [he, zero_add, sub_self]
  refine ⟨F (Pi.single 0 1) 0, (Pi.basisFun K ι).ext fun y => ?_⟩
  funext z
  simp only [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; rw [h2, mul_one]
  · rw [h1 y z h, mul_zero]

omit [Fintype ι] [AddCommGroup ι] in
theorem scalar_ne_zero [Nonempty ι] {F : (ι → K) →ₗ[K] (ι → K)} (hi : Function.Injective F)
    {c : K} (hc : F = c • LinearMap.id) : c ≠ 0 := by
  rintro rfl
  obtain ⟨y⟩ := ‹Nonempty ι›
  have := hi (show F (Pi.single y 1) = F 0 by rw [hc]; simp)
  simpa using congrFun this y

end Schur

/-! ### The four modules -/

section Four

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))

include hζ

omit [Fact (p ≠ 2)] in
theorem schur_dU (F : (ZMod p → K) →ₗ[K] (ZMod p → K))
    (hF : ∀ g f, F (repM (dU p) ζ g f) = repM (dU p) ζ g (F f)) :
    ∃ c : K, F = c • LinearMap.id := by
  refine schur hζ F hF (fun y z hyz => ⟨(1, 0, 0), fun h => hyz ?_⟩) (fun y z => ⟨(0, z - y), ?_⟩)
  · simp only [dU_wt] at h
    linear_combination -h
  · rw [dU_shift]; ring

theorem schur_dV (c : ZMod p) (hc : c ≠ 0) (n : ℕ)
    (F : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K))
    (hF : ∀ g f, F (repM (dV p c n) ζ g f) = repM (dV p c n) ζ g (F f)) :
    ∃ c : K, F = c • LinearMap.id := by
  refine schur hζ F hF (fun y z hyz => ?_) (fun y z => ⟨z - y, by rw [dV_shift]; abel⟩)
  by_cases h2 : y.2 = z.2
  · refine ⟨(1, 0, 0), fun h => hyz (Prod.ext ?_ h2)⟩
    simp only [dV_wt, ell_apply, h2] at h
    have := mul_left_cancel₀ hc h
    linear_combination -this
  · refine ⟨(0, 1, 0), fun h => h2 ?_⟩
    simp only [dV_wt, ell_apply] at h
    have : c * y.2 = c * z.2 := by linear_combination -h
    exact mul_left_cancel₀ hc this

/-- Intertwining data for the identity carry `(φ, Φ)` to a proportional pair. -/
theorem prop_of_inter_refl {φ φ' : ZMod p → K} {Φ Φ' : ZMod p × ZMod p → K}
    (A : Inter ζ (MulEquiv.refl (PM p)) φ φ' Φ Φ') :
    ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ (∀ x, φ' x = c * φ x) ∧ (∀ ab, Φ' ab = c' * Φ ab) := by
  have h2 := two_ne_zero_zmod p
  obtain ⟨l1, hl1⟩ := schur_dU hζ A.F1 A.h1
  obtain ⟨l2, hl2⟩ := schur_dV hζ 1 one_ne_zero 1 A.F2 A.h2
  obtain ⟨m1, hm1⟩ := schur_dV hζ 1 one_ne_zero 2 A.G1 A.k1
  obtain ⟨m2, hm2⟩ := schur_dV hζ 2 h2 2 A.G2 A.k2
  have nl1 := scalar_ne_zero A.i1 hl1
  have nl2 := scalar_ne_zero A.i2 hl2
  have nm1 := scalar_ne_zero A.j1 hm1
  have nm2 := scalar_ne_zero A.j2 hm2
  refine ⟨m1 / (l1 * l2), m2 / (l2 * l2), div_ne_zero nm1 (mul_ne_zero nl1 nl2),
    div_ne_zero nm2 (mul_ne_zero nl2 nl2), fun x => ?_, fun ab => ?_⟩
  · have key := congrFun (A.hπ (Pi.single x 1) (Pi.single (0, 0) 1)) (0 + x - 0, 0 - 1)
    simp only [hl1, hl2, hm1, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      piMap_single', Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, sub_zero, mul_one] at key
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero nl1 nl2)]
    linear_combination -key
  · have key := congrFun (A.hσ (Pi.single ab 1) (Pi.single 0 1))
      ((ab.1 + 0) / 2 - (ab.2 - 0) ^ 2 / 8, (ab.2 + 0) / 2)
    simp only [hl2, hm2, LinearMap.smul_apply, LinearMap.id_apply, map_smul, sigmaMap_single,
      Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, sub_zero, Pi.single_eq_same,
      mul_one] at key
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero nl2 nl2)]
    linear_combination -key

end Four

end Adm

end OddIso

end
