module

public import Mathlib

@[expose] public section

/-!
# The idempotents `ε_L`

For a finite group `G` and a subgroup `L`, `ε_L = |L|⁻¹ Σ_{x ∈ L} x ∈ ℚG` (paper,
"Conventions"). Generic facts: idempotency, absorption, centrality, products
`ε_H ε_{H'} = ε_{H ⊔ H'}`, augmentation.

Moved here from `Tools.lean` and `Kappa.lean` of `diegog-l/odd-iso-family-lean`, unchanged.
-/

noncomputable section

namespace OddIso

section EpsBasic

variable {G : Type} [Group G] [Finite G]

/-- The idempotent `ε_L = (1/|L|) Σ_{x ∈ L} x` of `ℚG`, for a subgroup `L`. -/
def epsIdem (L : Subgroup G) : MonoidAlgebra ℚ G :=
  letI := Fintype.ofFinite L
  ((Nat.card L : ℚ)⁻¹) • ∑ x : L, MonoidAlgebra.of ℚ G (x : G)

/-- `y · ε_L = ε_L` for `y ∈ L`. -/
theorem of_mul_epsIdem (L : Subgroup G) (y : L) :
    MonoidAlgebra.of ℚ G (y : G) * epsIdem L = epsIdem L := by
  let _ := Fintype.ofFinite L
  unfold epsIdem
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_
  rw [← map_mul]
  rfl

/-- `ε_L` is idempotent. -/
theorem epsIdem_idem (L : Subgroup G) :
    epsIdem L * epsIdem L = epsIdem L := by
  let _ := Fintype.ofFinite L
  have hcard : (Nat.card L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  conv_lhs => enter [1]; unfold epsIdem
  rw [smul_mul_assoc, Finset.sum_mul,
    Finset.sum_congr rfl (fun y _ => of_mul_epsIdem L y), Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- For `L` normal, `ε_L` is central in `ℚG`. -/
theorem epsIdem_central (L : Subgroup G) [L.Normal] (z : MonoidAlgebra ℚ G) :
    epsIdem L * z = z * epsIdem L := by
  let _ := Fintype.ofFinite L
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    unfold epsIdem
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    symm
    refine Fintype.sum_equiv (MulAut.conjNormal g : L ≃* L).toEquiv _ _ fun x => ?_
    rw [← map_mul, ← map_mul]
    congr 1
    simp [MulAut.conjNormal_apply]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

end EpsBasic

/-! ### Generic facts on `ε_L` -/

section EpsGeneric

variable {G : Type} [Group G] [Finite G]

/-- `ε_L x = ε_L` for `x ∈ L`. -/
theorem epsIdem_mul_of_mem (L : Subgroup G) {x : G} (hx : x ∈ L) :
    epsIdem L * MonoidAlgebra.of ℚ G x = epsIdem L := by
  let _ := Fintype.ofFinite L
  unfold epsIdem
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight (⟨x, hx⟩ : L)) _ _ (fun y => rfl)

/-- `x ε_L = ε_L` for `x ∈ L`. -/
theorem of_mul_epsIdem_of_mem (L : Subgroup G) {x : G} (hx : x ∈ L) :
    MonoidAlgebra.of ℚ G x * epsIdem L = epsIdem L :=
  of_mul_epsIdem L ⟨x, hx⟩

/-- `aug ε_L = 1`. -/
theorem aug_epsIdem (L : Subgroup G) :
    MonoidAlgebra.lift ℚ ℚ G 1 (epsIdem L) = 1 := by
  let _ := Fintype.ofFinite L
  unfold epsIdem
  rw [map_smul, map_sum]
  simp only [MonoidAlgebra.lift_of, MonoidHom.one_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- If every `x ∈ K` absorbs `b` from the left, then `ε_K b = b`. -/
theorem epsIdem_mul_of_absorb (K : Subgroup G) (b : MonoidAlgebra ℚ G)
    (hb : ∀ x ∈ K, MonoidAlgebra.of ℚ G x * b = b) : epsIdem K * b = b := by
  let _ := Fintype.ofFinite K
  unfold epsIdem
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [hb _ (Subtype.prop _)]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul]

/-- If every `x ∈ K` absorbs `b` from the right, then `b ε_K = b`. -/
theorem mul_epsIdem_of_absorb (K : Subgroup G) (b : MonoidAlgebra ℚ G)
    (hb : ∀ x ∈ K, b * MonoidAlgebra.of ℚ G x = b) : b * epsIdem K = b := by
  let _ := Fintype.ofFinite K
  unfold epsIdem
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [hb _ (Subtype.prop _)]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul]

theorem epsIdem_mul_of_le_sub (H H' : Subgroup G) (hle : H ≤ H') :
    epsIdem H * epsIdem H' = epsIdem H' :=
  epsIdem_mul_of_absorb H _ fun _ hx => of_mul_epsIdem_of_mem H' (hle hx)

theorem epsIdem_mul_of_ge (H H' : Subgroup G) (hle : H ≤ H') :
    epsIdem H' * epsIdem H = epsIdem H' :=
  mul_epsIdem_of_absorb H _ fun _ hx => epsIdem_mul_of_mem H' (hle hx)

/-- `ε_H` is central when `H` is. -/
theorem epsIdem_central_of_center (H : Subgroup G) (hH : H ≤ Subgroup.center G)
    (a : MonoidAlgebra ℚ G) : epsIdem H * a = a * epsIdem H := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    let _ := Fintype.ofFinite H
    unfold epsIdem
    rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp (hH h.2) g).symm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

/-- For central `H`, `ε_H ε_{H'} = ε_{H ⊔ H'}`. -/
theorem epsIdem_mul_sup (H H' : Subgroup G) (hH : H ≤ Subgroup.center G) :
    epsIdem H * epsIdem H' = epsIdem (H ⊔ H') := by
  set e := epsIdem H * epsIdem H'
  have habs : ∀ x ∈ H ⊔ H', e * MonoidAlgebra.of ℚ G x = e := by
    intro x hx
    rw [Subgroup.sup_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · rw [show e = epsIdem H' * epsIdem H from epsIdem_central_of_center H hH _, mul_assoc,
          epsIdem_mul_of_mem H hy]
      · rw [mul_assoc, epsIdem_mul_of_mem H' hy]
    | one => rw [map_one, mul_one]
    | mul y z _ _ hy hz => rw [map_mul, ← mul_assoc, hy, hz]
    | inv y _ hy =>
      calc e * MonoidAlgebra.of ℚ G y⁻¹
          = e * MonoidAlgebra.of ℚ G y * MonoidAlgebra.of ℚ G y⁻¹ := by rw [hy]
        _ = e := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  calc e = e * epsIdem (H ⊔ H') := (mul_epsIdem_of_absorb _ e habs).symm
    _ = epsIdem H * (epsIdem H' * epsIdem (H ⊔ H')) := mul_assoc _ _ _
    _ = epsIdem (H ⊔ H') := by
      rw [epsIdem_mul_of_le_sub H' _ le_sup_right, epsIdem_mul_of_le_sub H _ le_sup_left]

/-- `ε_L` through an enumeration of `L`. -/
theorem epsIdem_eq_sum (L : Subgroup G) {ι : Type} [Fintype ι] (g : ι → G)
    (hg : Function.Injective g) (hL : ∀ x, x ∈ L ↔ ∃ i, g i = x) :
    epsIdem L = ((Fintype.card ι : ℚ))⁻¹ • ∑ i, MonoidAlgebra.of ℚ G (g i) := by
  let e : ι ≃ L := Equiv.ofBijective (fun i => ⟨g i, (hL _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j h => hg (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := (hL x).1 x.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let _ := Fintype.ofFinite L
  unfold epsIdem
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun i => rfl)).symm

/-- For normal `L`: if `ε_L g = ε_L`, then `g ∈ L` (map `ℚG → ℚ(G/L)`, `ε_L ↦ 1`). -/
theorem mem_of_epsIdem_mul (L : Subgroup G) [L.Normal] {g : G}
    (h : epsIdem L * MonoidAlgebra.of ℚ G g = epsIdem L) : g ∈ L := by
  let _ := Fintype.ofFinite L
  set F := MonoidAlgebra.lift ℚ (MonoidAlgebra ℚ (G ⧸ L)) G
    ((MonoidAlgebra.of ℚ (G ⧸ L)).comp (QuotientGroup.mk' L))
  have hy : ∀ y : L, F (MonoidAlgebra.of ℚ G (y : G)) = 1 := fun y => by
    rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).2 y.2, map_one]
  have hε : F (epsIdem L) = 1 := by
    unfold epsIdem
    rw [map_smul, map_sum]
    simp_rw [hy]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul]
  have h2 := congrArg F h
  rw [map_mul, hε, one_mul, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, ← map_one (MonoidAlgebra.of ℚ (G ⧸ L))] at h2
  exact (QuotientGroup.eq_one_iff g).1 (MonoidAlgebra.of_injective h2)

omit [Finite G] in
theorem normal_of_le_center (H : Subgroup G) (hH : H ≤ Subgroup.center G) : H.Normal :=
  ⟨fun n hn g => by rw [Subgroup.mem_center_iff.mp (hH hn) g, mul_inv_cancel_right]; exact hn⟩

end EpsGeneric

end OddIso

end
