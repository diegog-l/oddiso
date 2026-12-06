module

public import OddIso.Adm.Schur

@[expose] public section

/-!
# The core of Theorem 7.7 (`thm:explicit`)

Let `A` be intertwining data for `ρ` (with `ρ(ā) = ā`) carrying `(φ, Φ₀)` to `(φ', Φ₁)`, where
`φ`, `φ'` have the support `J = {0, 1, 2}` (`{0, 1}` if `p = 3`) of `φ_η` (Theorem 7.7). By the
shape lemma and `peel`, `ρ` composed with the explicit chain is the identity. Composing `A`
with the chain's intertwining data and applying Schur's lemma, the `θ`-image of `(φ₀, Φ₁)` is proportional to `(φ₀, Φ₀)`.

* On `H₁` the image is `x ↦ ω^{E(x)} φ₀(x + k₄ - k₁)`; the support of `φ₀` forces `k₄ = k₁`, and
  constancy of `ω^E` on it forces `k₆ = 0`, `k₃ = k₂`.
* On `H₂`, in Fourier coordinates, the image is `ω^{Q(y)} Φ̂₁(y)` with
  `Q(n, b) = -k₃ b²/4 + n k₄ b - k₅ n²`; so `ω^Q Φ̂₁ = c' Φ̂₀`.
* If `k₃ = k₄ = k₅ = 0`, every family in the chain is trivial and `ρ` is inner.
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### The families at `k = 0` -/

section Zero

theorem f5_zero : f5 (0 : ZMod p) = MulEquiv.refl _ :=
  MulEquiv.ext fun x => PM.ext rfl (by simp [f5_apply]) (by simp [f5_apply])

theorem f4_zero : f4 (0 : ZMod p) = MulEquiv.refl _ :=
  MulEquiv.ext fun x => PM.ext rfl (by simp [f4_apply]) (by simp [f4_apply])

theorem f6_zero (hk : p = 3 → (0 : ZMod p) = 0) : f6 (0 : ZMod p) hk = MulEquiv.refl _ :=
  MulEquiv.ext fun x => PM.ext (by simp [f6_apply]) (by simp [f6_apply]) (by simp [f6_apply])

theorem tw1_zero : tw1 (0 : ZMod p) = MulEquiv.refl _ :=
  MulEquiv.ext fun x => PM.ext (by simp [tw1_apply]) rfl rfl

theorem tw2_zero : tw2 (0 : ZMod p) = MulEquiv.refl _ :=
  MulEquiv.ext fun x => PM.ext (by simp [tw2_apply]) rfl rfl

theorem tw3_zero : tw3 (0 : ZMod p) = MulEquiv.refl _ :=
  MulEquiv.ext fun x => PM.ext rfl (by simp [tw3_apply]) rfl

end Zero

/-! ### `φ₀` and its support -/

section Phi0

variable (p) (K : Type) [Field K]

/-- `φ₀ = δ₀ + δ₁ + δ₂` (`δ₀ + δ₁` if `p = 3`). -/
def phi0 : ZMod p → K := fun x => if x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3) then 1 else 0

variable {p K}

omit [Fact (p ≠ 2)] in
theorem phi0_ne_zero_iff (x : ZMod p) :
    phi0 p K x ≠ 0 ↔ (x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)) := by
  unfold phi0; split_ifs with h <;> simp [h]

omit [Fact (p ≠ 2)] in
theorem phi0_eq_one {x : ZMod p} (hx : x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)) : phi0 p K x = 1 :=
  ite_eq_left hx

variable (p K) in
/-- `φ_η = δ₀ + δ₁ + η δ₂` (`δ₀ + η δ₁` if `p = 3`), the parameter of Theorem 7.7. -/
def phiEta (η : K) : ZMod p → K := fun x =>
  if x = 0 then 1 else if x = 1 then (if p = 3 then η else 1) else if x = 2 ∧ p ≠ 3 then η else 0

omit [Fact (p ≠ 2)] in
theorem phiEta_ne_zero_iff {η : K} (hη : η ≠ 0) (x : ZMod p) :
    phiEta p K η x ≠ 0 ↔ (x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)) := by
  unfold phiEta
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : x = 1
  · rw [if_neg h0, if_pos h1]
    exact ⟨fun _ => Or.inr (Or.inl h1), fun _ => by split_ifs <;> simp [hη]⟩
  rw [if_neg h0, if_neg h1]
  by_cases h2 : x = 2 ∧ p ≠ 3
  · rw [if_pos h2]
    exact ⟨fun _ => Or.inr (Or.inr h2), fun _ => hη⟩
  · rw [if_neg h2]
    simp only [ne_eq, not_true_eq_false, false_iff]
    tauto

omit [Fact (p ≠ 2)] in
theorem phiEta_zero (η : K) : phiEta p K η 0 = 1 := by simp [phiEta]

theorem phiEta_one (η : K) : phiEta p K η 1 = if p = 3 then η else 1 := by
  have : (1 : ZMod p) ≠ 0 := one_ne_zero
  simp [phiEta]

theorem phiEta_two {η : K} (hp3 : p ≠ 3) : phiEta p K η 2 = η := by
  have h2 := two_ne_zero_zmod p
  have h21 : (2 : ZMod p) ≠ 1 := fun h => one_ne_zero (show (1 : ZMod p) = 0 by
    linear_combination h)
  simp [phiEta, h2, h21, hp3]

omit [Fact (p ≠ 2)] in
theorem three_ne_zero_zmod (h3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 this)

/-- The support of `φ₀` is not invariant under a non-trivial translation. -/
theorem shift_eq_zero (d : ZMod p)
    (h : ∀ x : ZMod p, ((x + d = 0 ∨ x + d = 1 ∨ (x + d = 2 ∧ p ≠ 3)) ↔
      (x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)))) : d = 0 := by
  have h2 := two_ne_zero_zmod p
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h0 := (h 0).2 (Or.inl rfl)
  simp only [zero_add] at h0
  rcases h0 with hd | hd | ⟨hd, hp3⟩
  · exact hd
  · exfalso
    by_cases hp3 : p = 3
    · have := (h 1).2 (Or.inr (Or.inl rfl))
      rw [hd, one_add_one_eq_two] at this
      rcases this with e | e | ⟨_, e⟩
      · exact h2 e
      · exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination e)
      · exact e hp3
    · have := (h 2).2 (Or.inr (Or.inr ⟨rfl, hp3⟩))
      rw [hd, show (2 : ZMod p) + 1 = 3 by norm_num] at this
      rcases this with e | e | ⟨e, _⟩
      · exact three_ne_zero_zmod hp3 e
      · exact h2 (by linear_combination e)
      · exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination e)
  · exfalso
    have := (h 2).2 (Or.inr (Or.inr ⟨rfl, hp3⟩))
    rw [hd, show (2 : ZMod p) + 2 = 4 by norm_num] at this
    rcases this with e | e | ⟨e, _⟩
    · exact h4 e
    · exact three_ne_zero_zmod hp3 (by linear_combination e)
    · exact h2 (by linear_combination e)

end Phi0

/-! ### Fourier transforms of shears and multipliers -/

section FourierLemmas

variable {K : Type} [Field K] {ω : K} (hω : IsPrimitiveRoot ω p)

include hω in
omit [Fact (p ≠ 2)] in
theorem four_shear (k : ZMod p) (Φ : ZMod p × ZMod p → K) (y : ZMod p × ZMod p) :
    four ω (fun ab => Φ (ab.1 - k * ab.2, ab.2)) y = ω ^ (y.1 * (k * y.2)).val * four ω Φ y := by
  rw [four_apply, four_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-(k * y.2))) _ _ (fun i => ?_)
  simp only [Equiv.coe_addRight, ← sub_eq_add_neg]
  have key : ω ^ (y.1 * i).val = ω ^ (y.1 * (k * y.2)).val * ω ^ (y.1 * (i - k * y.2)).val := by
    rw [← pow_val_add' hω]; congr 2; ring
  rw [key]; ring

omit [Fact (p ≠ 2)] in
theorem four_mul_snd (g : ZMod p → ZMod p) (Φ : ZMod p × ZMod p → K) (y : ZMod p × ZMod p) :
    four ω (fun ab => ω ^ (g ab.2).val * Φ ab) y = ω ^ (g y.2).val * four ω Φ y := by
  rw [four_apply, four_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end FourierLemmas

/-! ### The core argument -/

section Core

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))

local notation "ω" => omg p ζ

theorem isInter_of {ρ : PM p ≃* PM p} {φ φ' : ZMod p → K} {Φ Φ' : ZMod p × ZMod p → K}
    (A : Inter ζ ρ φ φ' Φ Φ') : IsInter (ζ := ζ) ρ (LinearMap.prodMap A.F1 A.F2) :=
  ⟨by rw [LinearMap.coe_prodMap]; exact A.i1.prodMap A.i2,
    fun g u => Prod.ext (A.h1 g u.1) (A.h2 g u.2)⟩

/-- The exponent on `H₁`. -/
def E1 (k1 k2 k3 k6 x : ZMod p) : ZMod p :=
  -k2 * x - 2 * k2 + k3 * (x - k1) + k6 * tri p (x - k1)

include hζ in
/-- The core of Theorem 7.7 (for `Γ₁`): intertwining data for `ρ` (with `ρ(ā) = ā`) carrying
`(φ, Φ₀)` to `(φ', Φ₁)`, where `φ` and `φ'` have support `J = {0, 1, 2}` (`{0, 1}` if `p = 3`).
Then `ω^{E(x)} φ'(x) = c φ(x)` for an explicit `E`; if `E` is constant on `J`, the `θ`-image
of `Φ₁` is proportional to `Φ₀` in Fourier coordinates (with the quadratic form
`Q(n, b) = -k₃ b²/4 + n k₄ b - k₅ n²`), and `ρ` is inner if `k₃ = k₄ = k₅ = 0`. -/
theorem core {ρ : PM p ≃* PM p} (ha : ρ aM = aM) {φ φ' : ZMod p → K}
    {Φ₀ Φ₁ : ZMod p × ZMod p → K}
    (hφ : ∀ x, φ x ≠ 0 ↔ (x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)))
    (hφ' : ∀ x, φ' x ≠ 0 ↔ (x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)))
    (A : Inter ζ ρ φ φ' Φ₀ Φ₁) :
    ∃ (E : ZMod p → ZMod p) (c : K), c ≠ 0 ∧ (∀ x, ω ^ (E x).val * φ' x = c * φ x) ∧
      ((E 0 = E 1 ∧ (p ≠ 3 → E 1 = E 2)) →
        ∃ (k3 k4 k5 : ZMod p) (c' : K), c' ≠ 0 ∧
          (∀ y, ω ^ (-k3 * y.2 ^ 2 / 4 + y.1 * (k4 * y.2) + -(k5 * y.1 ^ 2)).val *
            four ω Φ₁ y = c' * four ω Φ₀ y) ∧
          (k3 = 0 → k4 = 0 → k5 = 0 → ∃ g, ρ = MulAut.conj g)) := by
  have hω := omg_prim hζ
  have hp0 := p_ne_zero_K hζ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hζ1 : ζ ^ p ^ gammaP p = 1 := hζ.pow_eq_one
  have h2 := two_ne_zero_zmod p
  obtain ⟨k5, k4, k6, hk6, e, b, k3, k1, k2, hpeel⟩ :=
    peel hζ (shape_of_inter hζ ha (isInter_of A))
  let B := (((((((A.comp (interF5 hζ k5 _ _)).comp (interF4 hζ k4 _ _)).comp
    (interF6 hζ k6 hk6 _ _)).comp (interConj hζ1 (inE e) _ _)).comp
    (interConj hζ1 (inA b) _ _)).comp (interTw3 hζ k3 _ _)).comp (interTw1 hζ k1 _ _)).comp
    (interTw2 hζ k2 _ _)
  obtain ⟨c, c', hc, hc', h1, h2'⟩ := prop_of_inter_refl hζ (B.cast hpeel)
  -- `H₁`
  have hE : ∀ x, ω ^ (E1 k1 k2 k3 k6 x).val * φ' (x + (k4 - k1)) = c * φ x := by
    intro x
    rw [← h1 x, E1, pow_val_add' hω, pow_val_add' hω, show x + (k4 - k1) = x - k1 + k4 by ring]
    ring
  have hsupp : ∀ x, φ' (x + (k4 - k1)) ≠ 0 ↔ φ x ≠ 0 := by
    intro x
    rw [not_iff_not]
    constructor
    · intro h0
      have := hE x
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hc
    · intro h0
      have := hE x
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (ew_ne_zero hζ _)
  have hd : k4 - k1 = 0 := shift_eq_zero _ fun x => by
    rw [← hφ' (x + (k4 - k1)), ← hφ x]; exact hsupp x
  refine ⟨E1 k1 k2 k3 k6, c, hc, fun x => by rw [← hE x, hd, add_zero], ?_⟩
  rintro ⟨e01, e12⟩
  have hk6z : k6 = 0 := by
    by_cases hp3 : p = 3
    · exact hk6 hp3
    · have key : E1 k1 k2 k3 k6 0 - 2 * E1 k1 k2 k3 k6 1 + E1 k1 k2 k3 k6 2 = k6 * (2 / 2) := by
        simp only [E1, tri]; ring
      rw [div_self h2, mul_one] at key
      linear_combination -key + e01 - e12 hp3
  subst hk6z
  have hk32 : k3 = k2 := by
    have key : E1 k1 k2 k3 0 1 - E1 k1 k2 k3 0 0 = k3 - k2 := by simp only [E1]; ring
    linear_combination -key - e01
  -- `H₂`
  have hfun : (fun ab : ZMod p × ZMod p => ω ^ (-k3 * ab.2 ^ 2 / 4).val *
      fourInv ω (fun y => ω ^ (-(k5 * y.1 ^ 2)).val * four ω Φ₁ y) (ab.1 - k4 * ab.2, ab.2)) =
      c' • Φ₀ := by
    funext ab
    rw [Pi.smul_apply, smul_eq_mul, ← h2' ab]
    simp only [zero_mul, zero_div, ZMod.val_zero, pow_zero, one_mul]
  refine ⟨k3, k4, k5, c', hc', fun y => ?_, fun hk3 hk4 hk5 => ?_⟩
  · have := congrArg (fun F => four ω F y) hfun
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [four_mul_snd (fun b => -k3 * b ^ 2 / 4), four_shear hω k4, four_fourInv hω hp0] at this
    rw [← this, pow_val_add' hω, pow_val_add' hω]
    ring
  · have hk1 : k1 = 0 := by rw [← hk4]; linear_combination -hd
    have hk2 : k2 = 0 := by rw [← hk32, hk3]
    subst hk1 hk2 hk3 hk4 hk5
    rw [f5_zero, f4_zero, f6_zero, tw3_zero, tw1_zero, tw2_zero] at hpeel
    refine ⟨(inA b * inE e)⁻¹, MulEquiv.ext fun x => ?_⟩
    have hx := DFunLike.congr_fun hpeel x
    simp only [MulEquiv.trans_apply, MulEquiv.refl_apply, MulAut.conj_apply] at hx
    rw [MulAut.conj_apply]
    conv_rhs => rw [← hx]
    group

end Core

end Adm

end OddIso

end
