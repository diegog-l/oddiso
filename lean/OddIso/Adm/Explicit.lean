module

public import OddIso.Adm.Core

@[expose] public section

/-!
# M5: the explicit `Φ₀` and Lemma 5.5 (`lem:quad`)

`S₀ = {(1,0), (0,1), (1,1), (1,2)}`, `Ψ = 1_{S₀} - 1_{-S₀}` (odd) and `Φ₀ = fourInv Ψ`, so that
`Φ̂₀ = Ψ`.

* `quad`: if `Q` is constant on `S₀` for `Q(n,b) = -k₃b²/4 + n k₄ b - k₅ n²`, then
  `k₃ = k₄ = k₅ = 0`.
* `inner_of_inter`: intertwining data for `ρ` (with `ρ(ā) = ā`) fixing `(φ₀, Φ₀)` force `ρ` to be
  inner.
* `false_of_inter_frob`: data carrying `(φ₀, Φ₀)` to `(φ₀, Φ₁)` with `Φ̂₁(n,b) = Ψ(-n,b)` (the
  Frobenius twist, case `ε = -1`) cannot exist.
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

section Psi

variable (K : Type) [Field K]

/-- Membership in `S₀ = {(1,0), (0,1), (1,1), (1,2)}`. -/
def inS (y : ZMod p × ZMod p) : Prop := y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1) ∨ y = (1, 2)

instance (y : ZMod p × ZMod p) : Decidable (inS y) := by unfold inS; infer_instance

/-- `Ψ = 1_{S₀} - 1_{-S₀}`. -/
def Psi (y : ZMod p × ZMod p) : K := (if inS y then 1 else 0) - (if inS (-y) then 1 else 0)

variable {K}

omit [Fact (p ≠ 2)] in
theorem Psi_neg (y : ZMod p × ZMod p) : Psi K (-y) = -Psi K y := by
  simp only [Psi, neg_neg]; ring

theorem not_inS_neg_one (b : ZMod p) : ¬ inS ((-1, b) : ZMod p × ZMod p) := by
  have h2 := two_ne_zero_zmod p
  have h1 : (-1 : ZMod p) ≠ 1 := fun h => h2 (by linear_combination -h)
  have h0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  simp only [inS, Prod.mk.injEq]
  tauto

omit [Fact (p ≠ 2)] in
theorem Psi_of_inS {y : ZMod p × ZMod p} (hy : inS y) (hy' : ¬ inS (-y)) : Psi K y = 1 := by
  simp [Psi, hy, hy']

theorem Psi_10 : Psi K ((1, 0) : ZMod p × ZMod p) = 1 :=
  Psi_of_inS (Or.inl rfl) (by rw [Prod.neg_mk, neg_zero]; exact not_inS_neg_one 0)

theorem Psi_11 : Psi K ((1, 1) : ZMod p × ZMod p) = 1 :=
  Psi_of_inS (Or.inr (Or.inr (Or.inl rfl))) (by rw [Prod.neg_mk]; exact not_inS_neg_one _)

theorem Psi_12 : Psi K ((1, 2) : ZMod p × ZMod p) = 1 :=
  Psi_of_inS (Or.inr (Or.inr (Or.inr rfl))) (by rw [Prod.neg_mk]; exact not_inS_neg_one _)

theorem Psi_01 : Psi K ((0, 1) : ZMod p × ZMod p) = 1 := by
  have h2 := two_ne_zero_zmod p
  have h1 : (-1 : ZMod p) ≠ 1 := fun h => h2 (by linear_combination -h)
  refine Psi_of_inS (Or.inr (Or.inl rfl)) ?_
  rw [Prod.neg_mk, neg_zero]
  simp only [inS, Prod.mk.injEq, zero_ne_one, false_and, false_or, true_and]
  exact fun h => h.elim h1 id

theorem Psi_m10 : Psi K ((-1, 0) : ZMod p × ZMod p) = -1 := by
  rw [show ((-1, 0) : ZMod p × ZMod p) = -(1, 0) by rw [Prod.neg_mk, neg_zero], Psi_neg, Psi_10]

end Psi

section Explicit

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))

local notation "ω" => omg p ζ

variable (ζ) in
/-- `Φ₀ = fourInv Ψ`. -/
def Phi0 : ZMod p × ZMod p → K := fourInv ω (Psi K)

include hζ in
omit [Fact (p ≠ 2)] in
theorem four_Phi0 (y : ZMod p × ZMod p) : four ω (Phi0 ζ) y = Psi K y := by
  rw [Phi0, four_fourInv (omg_prim hζ) (p_ne_zero_K hζ)]

omit [Fact (p ≠ 2)] in
theorem Phi0_neg (y : ZMod p × ZMod p) : Phi0 ζ (-y) = -Phi0 ζ y := by
  simp only [Phi0, fourInv_apply, Prod.fst_neg, Prod.snd_neg]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun n => ?_)
  simp only [Equiv.neg_apply]
  rw [show -(n * -y.1) = -(-n * y.1) by ring, show ((n, -y.2) : ZMod p × ZMod p) = -(-n, y.2) by
    simp, Psi_neg]
  ring

/-- The quadratic form of `H₂`. -/
def Qf (k3 k4 k5 : ZMod p) (y : ZMod p × ZMod p) : ZMod p :=
  -k3 * y.2 ^ 2 / 4 + y.1 * (k4 * y.2) + -(k5 * y.1 ^ 2)

/-- Lemma 5.5 (`lem:quad`) for `S₀`. -/
theorem quad (k3 k4 k5 : ZMod p) (hA : Qf k3 k4 k5 (1, 0) = Qf k3 k4 k5 (0, 1))
    (hB : Qf k3 k4 k5 (1, 0) = Qf k3 k4 k5 (1, 1)) (hC : Qf k3 k4 k5 (1, 0) = Qf k3 k4 k5 (1, 2)) :
    k3 = 0 ∧ k4 = 0 ∧ k5 = 0 := by
  have h2 := two_ne_zero_zmod p
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have q10 : Qf k3 k4 k5 (1, 0) = -k5 := by simp only [Qf]; ring
  have q01 : Qf k3 k4 k5 (0, 1) = -(k3 / 4) := by simp only [Qf]; ring
  have q11 : Qf k3 k4 k5 (1, 1) = -(k3 / 4) + k4 - k5 := by simp only [Qf]; ring
  have q12 : Qf k3 k4 k5 (1, 2) = -(k3 * 4 / 4) + 2 * k4 - k5 := by simp only [Qf]; ring
  rw [mul_div_cancel_right₀ _ h4] at q12
  rw [q10, q01] at hA
  rw [q10, q11] at hB
  rw [q10, q12] at hC
  have hk3' : k3 = 4 * (k3 / 4) := by rw [mul_div_cancel₀ _ h4]
  have hu2 : 2 * (k3 / 4) = 0 := by linear_combination hC - 2 * hB - hk3'
  have hu : k3 / 4 = 0 := (mul_eq_zero.1 hu2).resolve_left h2
  refine ⟨by rw [hk3', hu, mul_zero], ?_, ?_⟩
  · linear_combination -hB + hu
  · linear_combination -hA + hu

include hζ in
/-- The elements of `Γ₁` fixing the point are inner: intertwining data for `ρ` (`ρ(ā) = ā`)
from `(φ, Φ₀)` to itself, with `φ` supported on `J`. -/
theorem inner_of_inter {ρ : PM p ≃* PM p} (ha : ρ aM = aM) {φ : ZMod p → K}
    (hφ : ∀ x, φ x ≠ 0 ↔ (x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)))
    (A : Inter ζ ρ φ φ (Phi0 ζ) (Phi0 ζ)) : ∃ g, ρ = MulAut.conj g := by
  have hω := omg_prim hζ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨E, c, -, hE, hrest⟩ := core hζ ha hφ hφ A
  have hconst : ∀ x, (x = 0 ∨ x = 1 ∨ (x = 2 ∧ p ≠ 3)) → ω ^ (E x).val = c := fun x hx =>
    mul_right_cancel₀ ((hφ x).2 hx) (hE x)
  obtain ⟨k3, k4, k5, c', -, hQ, hinner⟩ := hrest
    ⟨pow_val_inj hω ((hconst 0 (Or.inl rfl)).trans (hconst 1 (Or.inr (Or.inl rfl))).symm),
      fun hp3 => pow_val_inj hω ((hconst 1 (Or.inr (Or.inl rfl))).trans
        (hconst 2 (Or.inr (Or.inr ⟨rfl, hp3⟩))).symm)⟩
  have hval : ∀ y : ZMod p × ZMod p, Psi K y = 1 → ω ^ (Qf k3 k4 k5 y).val = c' := by
    intro y hy
    have := hQ y
    rwa [four_Phi0 hζ, hy, mul_one, mul_one] at this
  have e10 := hval _ Psi_10
  have hA := pow_val_inj hω (e10.trans (hval _ Psi_01).symm)
  have hB := pow_val_inj hω (e10.trans (hval _ Psi_11).symm)
  have hC := pow_val_inj hω (e10.trans (hval _ Psi_12).symm)
  obtain ⟨h3, h4, h5⟩ := quad k3 k4 k5 hA hB hC
  exact hinner h3 h4 h5

include hζ in
/-- The relation on `H₁` for data from `(φ_η, Φ₀)` to `(φ_{η'}, Φ₁)` forces
`(η'/η)^p = 1`. -/
theorem pow_p_of_inter {ρ : PM p ≃* PM p} (ha : ρ aM = aM) {η η' : K} (hη : η ≠ 0)
    (hη' : η' ≠ 0) {Φ₀ Φ₁ : ZMod p × ZMod p → K}
    (A : Inter ζ ρ (phiEta p K η) (phiEta p K η') Φ₀ Φ₁) : (η' / η) ^ p = 1 := by
  have hω := omg_prim hζ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨E, c, hc, hE, -⟩ := core hζ ha (phiEta_ne_zero_iff hη) (phiEta_ne_zero_iff hη') A
  have e0 := hE 0
  rw [phiEta_zero, phiEta_zero, mul_one, mul_one] at e0
  -- `ω^{E x - E 0} φ_{η'}(x) = φ_η(x)`, so `η'/η` is a power of `ω`
  have key : ∀ x, ω ^ (E x).val * phiEta p K η' x = ω ^ (E 0).val * phiEta p K η x := by
    intro x; rw [hE x, e0]
  have hpow : ∀ m : ZMod p, (ω ^ m.val) ^ p = 1 := fun m => by
    rw [← pow_mul, mul_comm, pow_mul, (hω.pow_eq_one), one_pow]
  have hne : ∀ m : ZMod p, ω ^ m.val ≠ 0 := fun m => ew_ne_zero hζ m
  by_cases hp3 : p = 3
  · have e1 := key 1
    rw [phiEta_one, phiEta_one, if_pos hp3, if_pos hp3] at e1
    have : η' / η = ω ^ (E 0).val / ω ^ (E 1).val := by
      rw [div_eq_div_iff hη (hne _)]; linear_combination e1
    rw [this, div_pow, hpow, hpow, div_one]
  · have e2 := key 2
    rw [phiEta_two hp3, phiEta_two hp3] at e2
    have : η' / η = ω ^ (E 0).val / ω ^ (E 2).val := by
      rw [div_eq_div_iff hη (hne _)]; linear_combination e2
    rw [this, div_pow, hpow, hpow, div_one]

end Explicit

end Adm

end OddIso

end
