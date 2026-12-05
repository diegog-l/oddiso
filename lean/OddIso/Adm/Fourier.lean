module

public import OddIso.Adm.Families

@[expose] public section

/-!
# M5: the Fourier transform in the first coordinate

For `ω` a primitive `p`-th root of unity in `K` (with `p ≠ 0` in `K`) and
`f : 𝔽_p × 𝔽_p → K`:
* `four ω f (n, j) = ∑ᵢ ω^{n i} f(i, j)`;
* `fourInv ω g (i, j) = p⁻¹ ∑ₙ ω^{-n i} g(n, j)`, the inverse (`fourInv_four`, `four_fourInv`);
* `ehat x = fourInv (δ_x)`, which form a basis (`fourBasis`). This basis diagonalises the
  intertwiner of `ν₃ = ρ₅` (no Gauss sums are needed).
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p]

section Fourier

variable {K : Type} [Field K] {ω : K} (hω : IsPrimitiveRoot ω p)

include hω

theorem pow_val_add' (a b : ZMod p) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact pow_val_add hω.pow_eq_one a b

/-- `∑ᵢ ω^{a i} = p [a = 0]`. -/
theorem sum_pow_val_mul (a : ZMod p) :
    ∑ i : ZMod p, ω ^ (a * i).val = if a = 0 then (p : K) else 0 := by
  split_ifs with ha
  · subst ha; simp
  · have e : ∑ i : ZMod p, ω ^ (a * i).val = ∑ i : ZMod p, ω ^ i.val :=
      Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun i => rfl)
    rw [e]
    have h1 := hω.geom_sum_eq_zero hp.out.one_lt
    obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
    subst hn
    show ∑ i : Fin (n + 1), ω ^ (i : ℕ) = 0
    rw [Fin.sum_univ_eq_sum_range (fun m => ω ^ m)]
    exact h1

omit hω in
variable (ω) in
/-- `four ω f (n, j) = ∑ᵢ ω^{n i} f(i, j)`. -/
def four : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) where
  toFun f y := ∑ i, ω ^ (y.1 * i).val * f (i, y.2)
  map_add' f g := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext y; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

omit hω in
variable (ω) in
/-- `fourInv ω g (i, j) = p⁻¹ ∑ₙ ω^{-n i} g(n, j)`. -/
def fourInv : (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) where
  toFun g y := (p : K)⁻¹ * ∑ n, ω ^ (-(n * y.1)).val * g (n, y.2)
  map_add' f g := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext y; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

omit hω in
theorem four_apply (f : ZMod p × ZMod p → K) (y : ZMod p × ZMod p) :
    four ω f y = ∑ i, ω ^ (y.1 * i).val * f (i, y.2) := rfl

omit hω in
theorem fourInv_apply (g : ZMod p × ZMod p → K) (y : ZMod p × ZMod p) :
    fourInv ω g y = (p : K)⁻¹ * ∑ n, ω ^ (-(n * y.1)).val * g (n, y.2) := rfl

variable (hp0 : (p : K) ≠ 0)
include hp0

theorem fourInv_four (f : ZMod p × ZMod p → K) : fourInv ω (four ω f) = f := by
  funext y
  simp only [fourInv_apply, four_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ i : ZMod p, ∑ n : ZMod p, ω ^ (-(n * y.1)).val * (ω ^ (n * i).val * f (i, y.2)) =
      (∑ n : ZMod p, ω ^ ((i - y.1) * n).val) * f (i, y.2) := by
    intro i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_assoc, ← pow_val_add' hω]; congr 2; ring
  simp only [← Finset.mul_sum, e, sum_pow_val_mul hω, sub_eq_zero]
  rw [Finset.sum_eq_single y.1]
  · simp [hp0]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem four_fourInv (g : ZMod p × ZMod p → K) : four ω (fourInv ω g) = g := by
  funext y
  simp only [fourInv_apply, four_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ n : ZMod p, ∑ i : ZMod p, ω ^ (y.1 * i).val * ((p : K)⁻¹ *
      (ω ^ (-(n * i)).val * g (n, y.2))) =
      (p : K)⁻¹ * ((∑ i : ZMod p, ω ^ ((y.1 - n) * i).val) * g (n, y.2)) := by
    intro n
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((y.1 - n) * i) = y.1 * i + -(n * i) by ring, pow_val_add' hω]; ring
  simp only [e, sum_pow_val_mul hω, sub_eq_zero]
  rw [Finset.sum_eq_single y.1]
  · simp [hp0]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem four_injective : Function.Injective (four ω : (ZMod p × ZMod p → K) → _) :=
  fun f g h => by rw [← fourInv_four hω hp0 f, h, fourInv_four hω hp0]

theorem fourInv_injective : Function.Injective (fourInv ω : (ZMod p × ZMod p → K) → _) :=
  fun f g h => by rw [← four_fourInv hω hp0 f, h, four_fourInv hω hp0]

/-- `fourInv` as a linear equivalence. -/
def fourEquiv : (ZMod p × ZMod p → K) ≃ₗ[K] (ZMod p × ZMod p → K) where
  toFun := fourInv ω
  invFun := four ω
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := four_fourInv hω hp0
  right_inv := fourInv_four hω hp0

/-- The basis `ê_x = fourInv δ_x`. -/
def fourBasis : Module.Basis (ZMod p × ZMod p) K (ZMod p × ZMod p → K) :=
  (Pi.basisFun K (ZMod p × ZMod p)).map (fourEquiv hω hp0)

omit hp0 in
variable (ω) in
/-- `ê_{(n, j)}(i, j') = p⁻¹ [j' = j] ω^{-n i}`. -/
def ehat (x : ZMod p × ZMod p) : ZMod p × ZMod p → K := fourInv ω (Pi.single x 1)

omit hω hp0 in
theorem ehat_apply (x y : ZMod p × ZMod p) :
    ehat ω x y = if y.2 = x.2 then (p : K)⁻¹ * ω ^ (-(x.1 * y.1)).val else 0 := by
  rw [ehat, fourInv_apply, Finset.sum_eq_single x.1]
  · by_cases h : y.2 = x.2
    · have : ((x.1, y.2) : ZMod p × ZMod p) = x := Prod.ext rfl h
      simp [h]
    · have : ((x.1, y.2) : ZMod p × ZMod p) ≠ x := fun e => h (by rw [← e])
      simp [this, h]
  · intro b _ hb
    have : ((b, y.2) : ZMod p × ZMod p) ≠ x := fun e => hb (congrArg Prod.fst e)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fourBasis_apply (x : ZMod p × ZMod p) : fourBasis hω hp0 x = ehat ω x := by
  simp [fourBasis, fourEquiv, ehat]

omit hp0 in
theorem four_ehat (hp0 : (p : K) ≠ 0) (x : ZMod p × ZMod p) :
    four ω (ehat ω x) = Pi.single x 1 := four_fourInv hω hp0 _

end Fourier

end Adm

end OddIso

end
