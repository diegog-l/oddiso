module

public import Mathlib
public import OddIso.Eps

@[expose] public section

/-!
# Section 2 of the paper: Tools

Conventions (paper, "Conventions"): groups act on the right, `x^g = g⁻¹ x g`.
Mathlib's `MulAut.conj g` is `x ↦ g x g⁻¹`; the proofs translate between the two
conventions where needed.

Formalized here: central primitive idempotents and corner rings, matrix units,
Lemma 2.2 (`lem_vanish`), Lemma 2.3 (`lem_clifford`), Proposition 2.4 (`hertweck_16_14`,
Hertweck's Lemma 16.14) and the first part of Lemma 2.6 (`lem_odd_burnside`: in odd order
the trivial character is the only real-valued irreducible one).

Not formalized: Lemma 2.1, Theorem 2.5 (strong approximation) and the remaining parts of
Lemma 2.6 (totally imaginary centres, Eichler's condition). Section 6 replaces Lemma 2.1 by
class sums (`Semi/Central.lean`), and Section 7 is proved by a route that avoids reduced norms
and strong approximation (see `Glob/Global.lean`).
-/

noncomputable section

namespace OddIso

open CategoryTheory

section Components

variable {A : Type*} [Ring A]

/-- `e` is a central primitive idempotent of `A`.
Formulation: "primitive" means nonzero and not a sum of two nonzero orthogonal
central idempotents, i.e. primitive among the *central* idempotents. -/
structure IsCentralPrimitiveIdem (e : A) : Prop where
  idem : IsIdempotentElem e
  central : e ∈ Set.center A
  ne_zero : e ≠ 0
  primitive : ∀ a b : A, IsIdempotentElem a → a ∈ Set.center A →
    IsIdempotentElem b → b ∈ Set.center A → a * b = 0 → a + b = e → a = 0 ∨ b = 0

theorem ringEquiv_mem_center {A' : Type*} [Ring A'] (σ : A ≃+* A') {a : A}
    (ha : a ∈ Set.center A) : σ a ∈ Set.center A' := by
  rw [Semigroup.mem_center_iff] at ha ⊢
  intro b
  have h := congrArg σ (ha (σ.symm b))
  rwa [map_mul, map_mul, RingEquiv.apply_symm_apply] at h

/-- Ring isomorphisms preserve central primitive idempotents. -/
theorem IsCentralPrimitiveIdem.map {A' : Type*} [Ring A'] (σ : A ≃+* A') {e : A}
    (he : IsCentralPrimitiveIdem e) : IsCentralPrimitiveIdem (σ e) where
  idem := he.idem.map σ
  central := ringEquiv_mem_center σ he.central
  ne_zero := fun h => he.ne_zero (σ.injective (h.trans (map_zero σ).symm))
  primitive := fun a b ha hac hb hbc hab hsum => by
    have h := he.primitive (σ.symm a) (σ.symm b) (ha.map σ.symm)
      (ringEquiv_mem_center σ.symm hac) (hb.map σ.symm) (ringEquiv_mem_center σ.symm hbc)
      (by rw [← map_mul, hab, map_zero])
      (by rw [← map_add, hsum, RingEquiv.symm_apply_apply])
    exact h.imp (fun h => σ.symm.injective (h.trans (map_zero _).symm))
      (fun h => σ.symm.injective (h.trans (map_zero _).symm))

/-- If `e` is central primitive and `f` is a central idempotent, then `e f` is `0` or `e`. -/
theorem IsCentralPrimitiveIdem.mul_eq {e f : A} (he : IsCentralPrimitiveIdem e)
    (hf : IsIdempotentElem f) (hfc : f ∈ Set.center A) : e * f = 0 ∨ e * f = e := by
  have hce := Semigroup.mem_center_iff.mp he.central
  have hcf := Semigroup.mem_center_iff.mp hfc
  have hef : IsIdempotentElem (e * f) := by
    change e * f * (e * f) = e * f
    calc _ = e * (f * e) * f := by simp only [mul_assoc]
      _ = e * (e * f) * f := by rw [hce f]
      _ = (e * e) * (f * f) := by simp only [mul_assoc]
      _ = e * f := by rw [he.idem.eq, hf.eq]
  have h1 : e * f * e = e * f := by rw [hce, ← mul_assoc, he.idem.eq]
  have h2 : e * (e * f) = e * f := by rw [← mul_assoc, he.idem.eq]
  have hefc : e * f ∈ Set.center A := Set.mul_mem_center he.central hfc
  have hdc : e - e * f ∈ Set.center A := by
    rw [Semigroup.mem_center_iff]
    intro b
    rw [mul_sub, sub_mul, hce b, Semigroup.mem_center_iff.mp hefc b]
  have hd : IsIdempotentElem (e - e * f) := by
    change (e - e * f) * (e - e * f) = e - e * f
    rw [sub_mul, mul_sub, mul_sub, he.idem.eq, h2, h1, hef.eq, sub_self, sub_zero]
  have h0 : e * f * (e - e * f) = 0 := by rw [mul_sub, h1, hef.eq, sub_self]
  rcases he.primitive _ _ hef hefc hd hdc h0 (add_sub_cancel _ _) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h).symm

/-- Two central primitive idempotents are equal or orthogonal. -/
theorem IsCentralPrimitiveIdem.eq_or_mul_eq_zero {e f : A} (he : IsCentralPrimitiveIdem e)
    (hf : IsCentralPrimitiveIdem f) : e = f ∨ e * f = 0 := by
  rcases he.mul_eq hf.idem hf.central with h | h
  · exact Or.inr h
  · rcases hf.mul_eq he.idem he.central with h' | h'
    · right
      rw [Semigroup.mem_center_iff.mp hf.central e, h']
    · left
      rw [← h, Semigroup.mem_center_iff.mp hf.central e, h']

/-- The underlying element of `A` of an element of the corner ring `e A e`. -/
def cornerVal {e : A} {he : IsIdempotentElem e} (x : he.Corner) : A :=
  Subtype.val (p := fun a => a ∈ Subsemigroup.corner e) x

theorem cornerVal_mem {e : A} {he : IsIdempotentElem e} (x : he.Corner) :
    cornerVal x ∈ Subsemigroup.corner e :=
  Subtype.property (p := fun a => a ∈ Subsemigroup.corner e) x

theorem cornerVal_injective {e : A} {he : IsIdempotentElem e} :
    Function.Injective (cornerVal : he.Corner → A) :=
  Subtype.val_injective (p := fun a => a ∈ Subsemigroup.corner e)

theorem cornerVal_sum {e : A} {he : IsIdempotentElem e} {ι : Type*} (s : Finset ι)
    (f : ι → he.Corner) : cornerVal (∑ i ∈ s, f i) = ∑ i ∈ s, cornerVal (f i) :=
  map_sum (⟨⟨cornerVal, rfl⟩, fun _ _ => rfl⟩ : he.Corner →+ A) f s

end Components

section Elementary

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
/-- Schur's lemma in operator form: a linear endomorphism commuting with the action on a
simple `V : FDRep ℂ G` is a scalar. -/
theorem schur_scalar (V : FDRep ℂ G) [Simple V] (T : V →ₗ[ℂ] V)
    (hT : ∀ g, T ∘ₗ V.ρ g = V.ρ g ∘ₗ T) : ∃ c : ℂ, T = c • LinearMap.id := by
  let f : V ⟶ V :=
    ⟨InducedCategory.homMk (ModuleCat.ofHom T), fun g => by
      ext1
      exact hT g⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ f
  refine ⟨c, ?_⟩
  have h := congrArg (fun F : V ⟶ V => F.hom.hom.hom) hc
  exact h.symm

omit [Finite G] in
/-- Lemma 2.2 (`lem:vanish`). Let `z ∈ Z(G)` and `x` conjugate to `xz`. If `χ` is
irreducible and `z ∉ ker χ`, then `χ(x) = 0`.
Here "irreducible character" is modelled as the character of a simple `FDRep ℂ G`,
and `z ∉ ker χ` as `ρ(z) ≠ 1`. -/
theorem lem_vanish (V : FDRep ℂ G) [Simple V] {z x : G}
    (hz : z ∈ Subgroup.center G) (hconj : IsConj x (x * z)) (hker : V.ρ z ≠ 1) :
    V.character x = 0 := by
  obtain ⟨c, hc⟩ := schur_scalar V (V.ρ z) (fun g => by
    change V.ρ z * V.ρ g = V.ρ g * V.ρ z
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g])
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hker (by rw [hc, one_smul]; rfl)
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have h1 : V.character (x * z) = V.character x := by
    rw [← hg, FDRep.char_conj]
  have h2 : V.character (x * z) = c * V.character x := by
    unfold FDRep.character
    rw [map_mul, hc]
    change LinearMap.trace ℂ V (V.ρ x ∘ₗ (c • LinearMap.id)) = _
    rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]
  have h3 : (c - 1) * V.character x = 0 := by
    rw [sub_mul, one_mul, ← h2, h1, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hc1)

/-- A full set of `m × m` matrix units in `B` gives `B ≅ Mat_m(E₀₀ B E₀₀)`, by
`b ↦ (E₀ᵢ b Eⱼ₀)`. (The inverse is `(cᵢⱼ) ↦ Σ Eᵢ₀ cᵢⱼ E₀ⱼ`.) -/
theorem matrixUnits_equiv {B : Type*} [Ring B] {m : ℕ} [NeZero m] (E : Fin m → Fin m → B)
    (hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1) :
    ∃ (h₀ : IsIdempotentElem (E 0 0)) (Θ : B ≃+* Matrix (Fin m) (Fin m) h₀.Corner),
      ∀ (b : B) (i j : Fin m), cornerVal (Θ b i j) = E 0 i * b * E j 0 := by
  have hm : ∀ i j l, E i j * E j l = E i l := fun i j l => by rw [hE, ite_eq_left rfl]
  have h₀ : IsIdempotentElem (E 0 0) := hm 0 0 0
  have hmem : ∀ (b : B) (i j : Fin m), E 0 i * b * E j 0 ∈ Subsemigroup.corner (E 0 0) := by
    intro b i j
    refine (Subsemigroup.mem_corner_iff h₀).mpr ⟨?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, hm]
    · rw [mul_assoc, hm]
  let F : B → Matrix (Fin m) (Fin m) h₀.Corner := fun b i j => ⟨E 0 i * b * E j 0, hmem b i j⟩
  have hF : ∀ b i j, cornerVal (F b i j) = E 0 i * b * E j 0 := fun _ _ _ => rfl
  let f : B →+* Matrix (Fin m) (Fin m) h₀.Corner :=
    { toFun := F
      map_zero' := by
        ext i j
        apply cornerVal_injective
        rw [hF, mul_zero, zero_mul]
        rfl
      map_one' := by
        ext i j
        apply cornerVal_injective
        rw [hF, mul_one, hE, Matrix.one_apply]
        split_ifs <;> rfl
      map_add' := fun a b => by
        ext i j
        apply cornerVal_injective
        rw [hF, mul_add, add_mul]
        rfl
      map_mul' := fun a b => by
        ext i j
        apply cornerVal_injective
        rw [hF, Matrix.mul_apply, cornerVal_sum]
        have h : ∀ k, cornerVal (F a i k * F b k j) = E 0 i * a * E k k * (b * E j 0) := by
          intro k
          change (E 0 i * a * E k 0) * (E 0 k * b * E j 0) = _
          rw [← hm k 0 k]
          simp only [mul_assoc]
        simp only [h]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
        simp only [mul_assoc] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h0 : ∀ i j, E 0 i * b * E j 0 = 0 := fun i j =>
      congrArg (fun M : Matrix (Fin m) (Fin m) h₀.Corner => cornerVal (M i j)) hb
    have h1 : ∀ i j, E i i * b * E j j = 0 := by
      intro i j
      rw [← hm i 0 i, ← hm j 0 j]
      calc _ = E i 0 * (E 0 i * b * E j 0) * E 0 j := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    calc b = (∑ i, E i i) * b * ∑ j, E j j := by rw [hsum, one_mul, mul_one]
      _ = 0 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ => h1 i j
  have hsurj : Function.Surjective f := by
    intro M
    refine ⟨∑ i, ∑ j, E i 0 * cornerVal (M i j) * E 0 j, ?_⟩
    ext k l
    apply cornerVal_injective
    change E 0 k * (∑ i, ∑ j, E i 0 * cornerVal (M i j) * E 0 j) * E l 0 = _
    have hterm : ∀ i j, E 0 k * (E i 0 * cornerVal (M i j) * E 0 j) * E l 0 =
        if k = i then (if j = l then cornerVal (M i j) else 0) else 0 := by
      intro i j
      have hc := (Subsemigroup.mem_corner_iff h₀).mp (cornerVal_mem (M i j))
      calc _ = (E 0 k * E i 0) * cornerVal (M i j) * (E 0 j * E l 0) := by
            simp only [mul_assoc]
        _ = _ := by
          rw [hE, hE]
          split_ifs
          · rw [hc.1, hc.2]
          · rw [mul_zero]
          · rw [zero_mul, zero_mul]
          · rw [mul_zero]
    simp only [Finset.mul_sum, Finset.sum_mul, hterm]
    simp
  exact ⟨h₀, RingEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ _ _ => rfl⟩

/-- Matrix units `E` with sum `eO` give `eO A eO ≅ Mat_m(eT S eT)` when `ι : S → A` is
injective, `E₀₀ = ι(eT)` and `E₀₀ A E₀₀` is the image of `eT S eT`. -/
theorem corner_matrix_equiv {A S : Type*} [Ring A] [Ring S] (ι : S →+* A)
    (hι : Function.Injective ι) {eT : S} (hT : IsIdempotentElem eT) {eO : A}
    (hO : IsIdempotentElem eO) {m : ℕ} [NeZero m] (E : Fin m → Fin m → A)
    (hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = eO)
    (hE00 : E 0 0 = ι eT) (hrange : ∀ z : A, ∃ w : S, ι (eT * w * eT) = ι eT * z * ι eT) :
    ∃ θ : hO.Corner ≃+* Matrix (Fin m) (Fin m) hT.Corner,
      ∀ (z : hO.Corner) (i j : Fin m),
        ι (cornerVal (θ z i j)) = E 0 i * cornerVal z * E j 0 := by
  have hOE : ∀ i j, eO * E i j = E i j := fun i j => by
    rw [← hsum, Finset.sum_mul]
    simp [hE]
  have hEO : ∀ i j, E i j * eO = E i j := fun i j => by
    rw [← hsum, Finset.mul_sum]
    simp [hE]
  let E' : Fin m → Fin m → hO.Corner := fun i j =>
    ⟨E i j, (Subsemigroup.mem_corner_iff hO).mpr ⟨hOE i j, hEO i j⟩⟩
  have hE' : ∀ i j k l, E' i j * E' k l = if j = k then E' i l else 0 := by
    intro i j k l
    apply cornerVal_injective
    change E i j * E k l = _
    rw [hE]
    split_ifs <;> rfl
  have hsum' : ∑ i, E' i i = 1 := by
    apply cornerVal_injective
    rw [cornerVal_sum]
    exact hsum
  obtain ⟨h₀, Θ, hΘ⟩ := matrixUnits_equiv E' hE' hsum'
  have hιc : ∀ w : hT.Corner, E 0 0 * ι (cornerVal w) = ι (cornerVal w) ∧
      ι (cornerVal w) * E 0 0 = ι (cornerVal w) := by
    intro w
    have hw := (Subsemigroup.mem_corner_iff hT).mp (cornerVal_mem w)
    rw [hE00, ← map_mul, ← map_mul, hw.1, hw.2]
    exact ⟨rfl, rfl⟩
  have hmem₁ : ∀ w : hT.Corner, ι (cornerVal w) ∈ Subsemigroup.corner eO := fun w =>
    (Subsemigroup.mem_corner_iff hO).mpr
      ⟨by rw [← (hιc w).1, ← mul_assoc, hOE], by rw [← (hιc w).2, mul_assoc, hEO]⟩
  let up : hT.Corner → hO.Corner := fun w => ⟨ι (cornerVal w), hmem₁ w⟩
  have hmem₂ : ∀ w : hT.Corner, up w ∈ Subsemigroup.corner (E' 0 0) := by
    intro w
    refine (Subsemigroup.mem_corner_iff h₀).mpr ⟨?_, ?_⟩
    · apply cornerVal_injective
      exact (hιc w).1
    · apply cornerVal_injective
      exact (hιc w).2
  let κ : hT.Corner →+* h₀.Corner :=
    { toFun := fun w => ⟨up w, hmem₂ w⟩
      map_zero' := by
        apply cornerVal_injective
        apply cornerVal_injective
        exact map_zero ι
      map_one' := by
        apply cornerVal_injective
        apply cornerVal_injective
        exact hE00.symm
      map_add' := fun v w => by
        apply cornerVal_injective
        apply cornerVal_injective
        exact map_add ι (cornerVal v) (cornerVal w)
      map_mul' := fun v w => by
        apply cornerVal_injective
        apply cornerVal_injective
        exact map_mul ι (cornerVal v) (cornerVal w) }
  have hκ : ∀ w, cornerVal (cornerVal (κ w)) = ι (cornerVal w) := fun _ => rfl
  have hκinj : Function.Injective κ := fun v w h =>
    cornerVal_injective (hι (by rw [← hκ, ← hκ, h]))
  have hκsurj : Function.Surjective κ := by
    intro u
    obtain ⟨w, hw⟩ := hrange (cornerVal (cornerVal u))
    refine ⟨⟨eT * w * eT, w, rfl⟩, ?_⟩
    apply cornerVal_injective
    apply cornerVal_injective
    change ι (eT * w * eT) = cornerVal (cornerVal u)
    have hu := (Subsemigroup.mem_corner_iff h₀).mp (cornerVal_mem u)
    have hu₁ : E 0 0 * cornerVal (cornerVal u) = cornerVal (cornerVal u) :=
      congrArg cornerVal hu.1
    have hu₂ : cornerVal (cornerVal u) * E 0 0 = cornerVal (cornerVal u) :=
      congrArg cornerVal hu.2
    rw [hw, ← hE00, hu₁, hu₂]
  let κe : hT.Corner ≃+* h₀.Corner := RingEquiv.ofBijective κ ⟨hκinj, hκsurj⟩
  refine ⟨Θ.trans κe.symm.mapMatrix, fun z i j => ?_⟩
  have h : κ ((Θ.trans κe.symm.mapMatrix) z i j) = Θ z i j :=
    κe.apply_symm_apply (Θ z i j)
  rw [← hκ, h, hΘ]
  rfl

omit [Finite G] in
/-- `{x ∈ G : x⁻¹ e x = e}`, for `e` in the group ring `kG`. -/
def stab {k : Type*} [CommRing k] (e : MonoidAlgebra k G) : Set G :=
  {x | MonoidAlgebra.of k G x⁻¹ * e * MonoidAlgebra.of k G x = e}

omit [Finite G] in
theorem of_inv_mul_of {k : Type*} [CommRing k] (x : G) :
    MonoidAlgebra.of k G x⁻¹ * MonoidAlgebra.of k G x = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

omit [Finite G] in
theorem of_mul_of_inv {k : Type*} [CommRing k] (x : G) :
    MonoidAlgebra.of k G x * MonoidAlgebra.of k G x⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

omit [Finite G] in
theorem inv_mem_stab {k : Type*} [CommRing k] {e : MonoidAlgebra k G} {x : G}
    (hx : x ∈ stab e) : x⁻¹ ∈ stab e := by
  change MonoidAlgebra.of k G x⁻¹ * e * MonoidAlgebra.of k G x = e at hx
  change MonoidAlgebra.of k G x⁻¹⁻¹ * e * MonoidAlgebra.of k G x⁻¹ = e
  rw [inv_inv]
  calc _ = MonoidAlgebra.of k G x * (MonoidAlgebra.of k G x⁻¹ * e *
        MonoidAlgebra.of k G x) * MonoidAlgebra.of k G x⁻¹ := by rw [hx]
    _ = (MonoidAlgebra.of k G x * MonoidAlgebra.of k G x⁻¹) * e *
        (MonoidAlgebra.of k G x * MonoidAlgebra.of k G x⁻¹) := by simp only [mul_assoc]
    _ = e := by rw [of_mul_of_inv, one_mul, mul_one]

omit [Finite G] in
/-- If `e` is orthogonal to its conjugates other than itself, then `e y e = 0` for
`y` outside the stabiliser of `e`. -/
theorem clifford_corner {k : Type*} [CommRing k] (e : MonoidAlgebra k G)
    (he : IsIdempotentElem e)
    (horth : ∀ x : G, x ∉ stab e →
      e * (MonoidAlgebra.of k G x⁻¹ * e * MonoidAlgebra.of k G x) = 0 ∧
        (MonoidAlgebra.of k G x⁻¹ * e * MonoidAlgebra.of k G x) * e = 0)
    (y : G) (hy : y ∉ stab e) : e * MonoidAlgebra.of k G y * e = 0 := by
  have hy' : y⁻¹ ∉ stab e := fun h => hy (by simpa using inv_mem_stab h)
  have h := (horth y⁻¹ hy').1
  rw [inv_inv] at h
  calc _ = e * (MonoidAlgebra.of k G y * e *
        (MonoidAlgebra.of k G y⁻¹ * MonoidAlgebra.of k G y)) := by
          rw [of_inv_mul_of, mul_one, mul_assoc]
    _ = e * (MonoidAlgebra.of k G y * e * MonoidAlgebra.of k G y⁻¹) *
        MonoidAlgebra.of k G y := by simp only [mul_assoc]
    _ = 0 := by rw [h, zero_mul]

omit [Finite G] in
/-- If `e` is orthogonal to its conjugates other than itself, the elements
`E i j = g_i⁻¹ e g_j` multiply like matrix units. -/
theorem clifford_matrix_units {k : Type*} [CommRing k] (e : MonoidAlgebra k G)
    (he : IsIdempotentElem e)
    (horth : ∀ x : G, x ∉ stab e →
      e * (MonoidAlgebra.of k G x⁻¹ * e * MonoidAlgebra.of k G x) = 0 ∧
        (MonoidAlgebra.of k G x⁻¹ * e * MonoidAlgebra.of k G x) * e = 0)
    {m : ℕ} (g : Fin m → G) (hg : ∀ j k, j ≠ k → g j * (g k)⁻¹ ∉ stab e) :
    let E : Fin m → Fin m → MonoidAlgebra k G := fun i j =>
      MonoidAlgebra.of k G (g i)⁻¹ * e * MonoidAlgebra.of k G (g j)
    ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := by
  intro E i j r l
  have h1 : E i j * E r l = MonoidAlgebra.of k G (g i)⁻¹ *
      (e * MonoidAlgebra.of k G (g j * (g r)⁻¹) * e) * MonoidAlgebra.of k G (g l) := by
    change MonoidAlgebra.of k G (g i)⁻¹ * e * MonoidAlgebra.of k G (g j) *
      (MonoidAlgebra.of k G (g r)⁻¹ * e * MonoidAlgebra.of k G (g l)) = _
    rw [map_mul]
    simp only [mul_assoc]
  rw [h1]
  split_ifs with hjr
  · subst hjr
    rw [mul_inv_cancel, map_one, mul_one, he.eq]
  · rw [clifford_corner e he horth _ (hg j r hjr), mul_zero, zero_mul]

omit [Finite G] in
/-- For `L ⊴ G`, a central primitive idempotent of `ℚL` is orthogonal to each of its
conjugates other than itself. -/
theorem conj_cpi_orth (L : Subgroup G) [L.Normal] (e : MonoidAlgebra ℚ L)
    (he : IsCentralPrimitiveIdem e) (x : G)
    (hx : x ∉ stab (MonoidAlgebra.mapDomainRingHom ℚ L.subtype e)) :
    MonoidAlgebra.mapDomainRingHom ℚ L.subtype e *
      (MonoidAlgebra.of ℚ G x⁻¹ * MonoidAlgebra.mapDomainRingHom ℚ L.subtype e *
        MonoidAlgebra.of ℚ G x) = 0 := by
  let σ : MonoidAlgebra ℚ L ≃+* MonoidAlgebra ℚ L :=
    MonoidAlgebra.mapDomainRingEquiv ℚ (MulAut.conjNormal x⁻¹ : L ≃* L)
  have hσ : ∀ a : MonoidAlgebra ℚ L,
      MonoidAlgebra.mapDomainRingHom ℚ L.subtype (σ a) =
        MonoidAlgebra.of ℚ G x⁻¹ * MonoidAlgebra.mapDomainRingHom ℚ L.subtype a *
          MonoidAlgebra.of ℚ G x := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of l => simp [σ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add, add_mul]
    | smul r a ha =>
      rw [map_rat_smul σ, map_rat_smul, ha, map_rat_smul, mul_smul_comm, smul_mul_assoc]
  rw [← hσ, ← map_mul]
  rcases he.eq_or_mul_eq_zero (he.map σ) with h | h
  · refine absurd ?_ hx
    change _ * _ * _ = _
    rw [← hσ, ← h]
  · rw [h, map_zero]

/-- The inertia group `T = {x : x⁻¹ e x = e}` in `G` of an element `e` of `ℚL`. -/
def inertia (L : Subgroup G) (e : MonoidAlgebra ℚ L) : Subgroup G where
  carrier := stab (MonoidAlgebra.mapDomainRingHom ℚ L.subtype e)
  one_mem' := by
    change _ * _ * _ = _
    rw [inv_one, map_one, one_mul, mul_one]
  mul_mem' := by
    intro x y hx hy
    change _ * _ * _ = _ at hx hy ⊢
    rw [mul_inv_rev, map_mul, map_mul]
    calc _ = MonoidAlgebra.of ℚ G y⁻¹ * (MonoidAlgebra.of ℚ G x⁻¹ *
          MonoidAlgebra.mapDomainRingHom ℚ L.subtype e * MonoidAlgebra.of ℚ G x) *
          MonoidAlgebra.of ℚ G y := by simp only [mul_assoc]
      _ = _ := by rw [hx, hy]
  inv_mem' := by
    intro x hx
    change _ * _ * _ = _ at hx ⊢
    have h1 : MonoidAlgebra.of ℚ G x * MonoidAlgebra.of ℚ G x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [inv_inv]
    conv_lhs => rw [← hx]
    calc _ = (MonoidAlgebra.of ℚ G x * MonoidAlgebra.of ℚ G x⁻¹) *
          MonoidAlgebra.mapDomainRingHom ℚ L.subtype e *
          (MonoidAlgebra.of ℚ G x * MonoidAlgebra.of ℚ G x⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [h1, one_mul, mul_one]

omit [Finite G] in
/-- `L ≤ T` when `e` is central in `ℚL`. -/
theorem le_inertia (L : Subgroup G) {e : MonoidAlgebra ℚ L}
    (he : e ∈ Set.center (MonoidAlgebra ℚ L)) : L ≤ inertia L e := by
  intro x hx
  have hof : ∀ l : L, MonoidAlgebra.mapDomainRingHom ℚ L.subtype (MonoidAlgebra.of ℚ L l) =
      MonoidAlgebra.of ℚ G (l : G) := fun l => by simp
  change MonoidAlgebra.of ℚ G x⁻¹ * _ * MonoidAlgebra.of ℚ G x = _
  have h1 := hof ⟨x, hx⟩
  have h2 := hof (⟨x, hx⟩⁻¹)
  change _ = MonoidAlgebra.of ℚ G x at h1
  change _ = MonoidAlgebra.of ℚ G x⁻¹ at h2
  rw [← h1, ← h2, ← map_mul, ← map_mul]
  congr 1
  rw [← (Set.mem_center_iff.mp he).comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    mul_one]

/-- `e_O = Σ_j g_j⁻¹ e g_j`, as an element of `RG`, for `e ∈ RL`. -/
def orbitIdem (L : Subgroup G) (R : Subring ℚ) (e : MonoidAlgebra R L) {m : ℕ}
    (g : Fin m → G) : MonoidAlgebra R G :=
  ∑ j, MonoidAlgebra.of R G (g j)⁻¹ * MonoidAlgebra.mapDomainRingHom R L.subtype e *
    MonoidAlgebra.of R G (g j)

omit [Finite G] in
/-- An element of `kG` commuting with every element of `G` is central. -/
theorem mem_center_of_commute_of {k : Type*} [CommRing k] {z : MonoidAlgebra k G}
    (h : ∀ y : G, z * MonoidAlgebra.of k G y = MonoidAlgebra.of k G y * z) :
    z ∈ Set.center (MonoidAlgebra k G) := by
  rw [Semigroup.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of y => exact (h y).symm
  | add b c hb hc => rw [add_mul, mul_add, hb, hc]
  | smul r b hb => rw [smul_mul_assoc, mul_smul_comm, hb]

omit [Finite G] in
/-- Lemma 2.3 (`lem:clifford`). Let `L ⊴ G`, let `R` be a subring of `ℚ`, and let `e` be a
central primitive idempotent of `ℚL` lying in `RL`. Let `T = {x : x⁻¹ e x = e}`, let
`G = ⊔ T g_j` (`j = 1, …, m`, `g_1 = 1`) and `e_O = Σ_j g_j⁻¹ e g_j`. Then `e_O` is a
central idempotent of `ℚG` lying in `RG`, and `θ(z)_{ij} = e g_i z g_j⁻¹ e` is an
isomorphism of `R`-algebras `e_O RG → Mat_m(e RT)`.

Formulation:
* `e` is given as an element of `RL`, and its image in `ℚL` is assumed central primitive;
  in the same way `e_O` is an element of `RG`, and its image in `ℚG` is central.
* Indices run over `Fin m`, so `g_1` is `g 0`. "`G = ⊔ T g_j`" says that each `x ∈ G` lies
  in `T g_j`, i.e. `x g_j⁻¹ ∈ T`, for exactly one `j`.
* `e_O RG` and `e RT` are the corner rings `e_O RG e_O` and `e RT e`. The second one is
  taken in the group ring `RT`, using `L ≤ T` (`le_inertia`) to see `e` in `RT`.
* The formula for `θ` is an equation in `RG`, via the inclusion `RT → RG`.
* Corners have no `Algebra R` instance in Mathlib, so `θ` is a ring isomorphism together
  with an explicit `R`-linearity clause. -/
theorem lem_clifford (L : Subgroup G) [L.Normal] (R : Subring ℚ) (e : MonoidAlgebra R L)
    (he : IsCentralPrimitiveIdem (MonoidAlgebra.mapRingHom L R.subtype e))
    {m : ℕ} [NeZero m] (g : Fin m → G) (hg₁ : g 0 = 1)
    (hg : ∀ x : G, ∃! j, x * (g j)⁻¹ ∈ inertia L (MonoidAlgebra.mapRingHom L R.subtype e)) :
    ∃ (hO : IsIdempotentElem (orbitIdem L R e g))
      (hT : IsIdempotentElem (MonoidAlgebra.mapDomainRingHom R
        (Subgroup.inclusion (le_inertia L he.central)) e)),
      MonoidAlgebra.mapRingHom G R.subtype (orbitIdem L R e g) ∈
        Set.center (MonoidAlgebra ℚ G) ∧
      ∃ θ : hO.Corner ≃+* Matrix (Fin m) (Fin m) hT.Corner,
        (∀ (r : R) (z z' : hO.Corner), cornerVal z' = r • cornerVal z →
          ∀ i j, cornerVal (θ z' i j) = r • cornerVal (θ z i j)) ∧
        ∀ (z : hO.Corner) (i j : Fin m),
          MonoidAlgebra.mapDomainRingHom R
              (inertia L (MonoidAlgebra.mapRingHom L R.subtype e)).subtype
              (cornerVal (θ z i j)) =
            MonoidAlgebra.mapDomainRingHom R L.subtype e * MonoidAlgebra.of R G (g i) *
              cornerVal z * MonoidAlgebra.of R G (g j)⁻¹ *
              MonoidAlgebra.mapDomainRingHom R L.subtype e := by
  -- Notation: `ρ : RG → ℚG`, `T` the inertia group, `ι : RT → RG`, `a` the image of `e` in
  -- `RG`, `eT` the image of `e` in `RT`.
  let T : Subgroup G := inertia L (MonoidAlgebra.mapRingHom L R.subtype e)
  let ρ : MonoidAlgebra R G →+* MonoidAlgebra ℚ G := MonoidAlgebra.mapRingHom G R.subtype
  let ι : MonoidAlgebra R T →+* MonoidAlgebra R G :=
    MonoidAlgebra.mapDomainRingHom R T.subtype
  let a : MonoidAlgebra R G := MonoidAlgebra.mapDomainRingHom R L.subtype e
  let eT : MonoidAlgebra R T := MonoidAlgebra.mapDomainRingHom R
    (Subgroup.inclusion (le_inertia L he.central)) e
  have hρ : Function.Injective ρ :=
    MonoidAlgebra.map_injective (R.subtype : R →+ ℚ) Subtype.val_injective
  have hρL : Function.Injective (MonoidAlgebra.mapRingHom L R.subtype) :=
    MonoidAlgebra.map_injective (R.subtype : R →+ ℚ) Subtype.val_injective
  have hι : Function.Injective ι := MonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hρof : ∀ y : G, ρ (MonoidAlgebra.of R G y) = MonoidAlgebra.of ℚ G y := fun y => by
    simp [ρ]
  have hιof : ∀ t : T, ι (MonoidAlgebra.of R T t) = MonoidAlgebra.of R G (t : G) :=
    fun t => by simp [ι]
  have hιsmul : ∀ (r : R) (w : MonoidAlgebra R T), ι (r • w) = r • ι w := fun r w =>
    map_smul (MonoidAlgebra.mapDomainAlgHom R R T.subtype) r w
  have hρa : ρ a = MonoidAlgebra.mapDomainRingHom ℚ L.subtype
      (MonoidAlgebra.mapRingHom L R.subtype e) :=
    RingHom.congr_fun
      (MonoidAlgebra.mapRingHom_comp_mapDomainRingHom R.subtype L.subtype) e
  have hιe : ι eT = a := by
    change ((MonoidAlgebra.mapDomainRingHom R T.subtype).comp
      (MonoidAlgebra.mapDomainRingHom R
        (Subgroup.inclusion (le_inertia L he.central)))) e = a
    rw [← MonoidAlgebra.mapDomainRingHom_comp]
    rfl
  have heR : IsIdempotentElem e := by
    apply hρL
    rw [map_mul]
    exact he.idem.eq
  have ha : IsIdempotentElem a := heR.map (MonoidAlgebra.mapDomainRingHom R L.subtype)
  have hT : IsIdempotentElem eT := heR.map (MonoidAlgebra.mapDomainRingHom R
    (Subgroup.inclusion (le_inertia L he.central)))
  have hst : ∀ y, y ∈ stab a ↔ y ∈ T := fun y => by
    change MonoidAlgebra.of R G y⁻¹ * a * MonoidAlgebra.of R G y = a ↔
      MonoidAlgebra.of ℚ G y⁻¹ * MonoidAlgebra.mapDomainRingHom ℚ L.subtype
        (MonoidAlgebra.mapRingHom L R.subtype e) * MonoidAlgebra.of ℚ G y =
        MonoidAlgebra.mapDomainRingHom ℚ L.subtype (MonoidAlgebra.mapRingHom L R.subtype e)
    rw [← hρa, ← hρof y⁻¹, ← hρof y, ← map_mul, ← map_mul]
    exact hρ.eq_iff.symm
  -- Orthogonality of the conjugates, first in `ℚG`, then in `RG`.
  have horth₁ : ∀ x : G, x ∉ stab a →
      a * (MonoidAlgebra.of R G x⁻¹ * a * MonoidAlgebra.of R G x) = 0 := fun x hx => by
    apply hρ
    rw [map_mul, map_mul, map_mul, hρof, hρof, hρa, map_zero]
    exact conj_cpi_orth L _ he x (fun h => hx ((hst x).mpr h))
  have horth : ∀ x : G, x ∉ stab a →
      a * (MonoidAlgebra.of R G x⁻¹ * a * MonoidAlgebra.of R G x) = 0 ∧
        (MonoidAlgebra.of R G x⁻¹ * a * MonoidAlgebra.of R G x) * a = 0 := by
    intro x hx
    refine ⟨horth₁ x hx, ?_⟩
    have h := horth₁ x⁻¹ (fun h => hx (by simpa using inv_mem_stab h))
    rw [inv_inv] at h
    calc _ = MonoidAlgebra.of R G x⁻¹ * a * MonoidAlgebra.of R G x * a *
          (MonoidAlgebra.of R G x⁻¹ * MonoidAlgebra.of R G x) := by
            rw [of_inv_mul_of, mul_one]
      _ = MonoidAlgebra.of R G x⁻¹ *
          (a * (MonoidAlgebra.of R G x * a * MonoidAlgebra.of R G x⁻¹)) *
          MonoidAlgebra.of R G x := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  have hgT : ∀ j k, g j * (g k)⁻¹ ∈ T → j = k := fun j k h =>
    (hg (g j)).unique (by rw [mul_inv_cancel]; exact T.one_mem) h
  let E : Fin m → Fin m → MonoidAlgebra R G := fun i j =>
    MonoidAlgebra.of R G (g i)⁻¹ * a * MonoidAlgebra.of R G (g j)
  have hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0 :=
    clifford_matrix_units a ha horth g (fun j k hjk h => hjk (hgT j k ((hst _).mp h)))
  let eO : MonoidAlgebra R G := orbitIdem L R e g
  have heO : eO = ∑ j, E j j := rfl
  have hEO : ∀ i j, E i j * eO = E i j := fun i j => by
    rw [heO, Finset.mul_sum]
    simp [hE]
  have hO : IsIdempotentElem eO := by
    calc eO * eO = ∑ j, E j j * eO := by rw [← Finset.sum_mul, ← heO]
      _ = ∑ j, E j j := Finset.sum_congr rfl (fun j _ => hEO j j)
      _ = eO := heO.symm
  -- `e_O` commutes with `G`: right multiplication by `y` permutes the cosets `T g_j`.
  have hconj : ∀ y : G,
      MonoidAlgebra.of R G y⁻¹ * eO * MonoidAlgebra.of R G y = eO := by
    intro y
    choose π hπ _ using fun j => hg (g j * y)
    have hπ' : ∀ j, g j * y * (g (π j))⁻¹ ∈ T := hπ
    have hπinj : Function.Injective π := by
      intro i j hij
      apply hgT
      have h := T.mul_mem (hπ' i) (T.inv_mem (hπ' j))
      rw [hij] at h
      have h2 : g i * y * (g (π j))⁻¹ * (g j * y * (g (π j))⁻¹)⁻¹ = g i * (g j)⁻¹ := by
        group
      rwa [h2] at h
    have hπbij : Function.Bijective π := Finite.injective_iff_bijective.mp hπinj
    rw [heO, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_bijective π hπbij _ _ fun j => ?_
    have ht := (hst _).mpr (hπ' j)
    change MonoidAlgebra.of R G (g j * y * (g (π j))⁻¹)⁻¹ * a *
      MonoidAlgebra.of R G (g j * y * (g (π j))⁻¹) = a at ht
    change MonoidAlgebra.of R G y⁻¹ * (MonoidAlgebra.of R G (g j)⁻¹ * a *
      MonoidAlgebra.of R G (g j)) * MonoidAlgebra.of R G y =
      MonoidAlgebra.of R G (g (π j))⁻¹ * a * MonoidAlgebra.of R G (g (π j))
    have h3 : (g j * y * (g (π j))⁻¹) * g (π j) = g j * y := by group
    have h4 : (g (π j))⁻¹ * (g j * y * (g (π j))⁻¹)⁻¹ = y⁻¹ * (g j)⁻¹ := by group
    conv_rhs => rw [← ht]
    calc _ = MonoidAlgebra.of R G (y⁻¹ * (g j)⁻¹) * a *
          MonoidAlgebra.of R G (g j * y) := by
            rw [map_mul, map_mul]
            simp only [mul_assoc]
      _ = MonoidAlgebra.of R G ((g (π j))⁻¹ * (g j * y * (g (π j))⁻¹)⁻¹) * a *
          MonoidAlgebra.of R G ((g j * y * (g (π j))⁻¹) * g (π j)) := by rw [h3, h4]
      _ = _ := by
            rw [map_mul (MonoidAlgebra.of R G) (g (π j))⁻¹,
              map_mul (MonoidAlgebra.of R G) _ (g (π j))]
            simp only [mul_assoc]
  have hcenter : ρ eO ∈ Set.center (MonoidAlgebra ℚ G) := by
    apply mem_center_of_commute_of
    intro y
    rw [← hρof y, ← map_mul, ← map_mul]
    congr 1
    conv_rhs => rw [← hconj y]
    calc _ = (MonoidAlgebra.of R G y * MonoidAlgebra.of R G y⁻¹) * eO *
          MonoidAlgebra.of R G y := by rw [of_mul_of_inv, one_mul]
      _ = _ := by simp only [mul_assoc]
  have hE00 : E 0 0 = ι eT := by
    change MonoidAlgebra.of R G (g 0)⁻¹ * a * MonoidAlgebra.of R G (g 0) = ι eT
    rw [hg₁, inv_one, map_one, one_mul, mul_one, hιe]
  -- `a RG a` is the image of `e RT e`.
  have hrange : ∀ z : MonoidAlgebra R G, ∃ w : MonoidAlgebra R T,
      ι (eT * w * eT) = a * z * a := by
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of y =>
      by_cases hy : y ∈ T
      · exact ⟨MonoidAlgebra.of R T ⟨y, hy⟩, by rw [map_mul, map_mul, hιe, hιof]⟩
      · refine ⟨0, ?_⟩
        rw [mul_zero, zero_mul, map_zero]
        exact (clifford_corner a ha horth y (fun h => hy ((hst y).mp h))).symm
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨w₁, hw₁⟩ := h₁
      obtain ⟨w₂, hw₂⟩ := h₂
      exact ⟨w₁ + w₂, by rw [mul_add, add_mul, map_add, hw₁, hw₂, mul_add, add_mul]⟩
    | smul r z h =>
      obtain ⟨w, hw⟩ := h
      exact ⟨r • w, by
        rw [mul_smul_comm, smul_mul_assoc, hιsmul, hw, mul_smul_comm, smul_mul_assoc]⟩
  obtain ⟨θ, hθ'⟩ := corner_matrix_equiv ι hι hT hO E hE heO.symm hE00
    (fun z => by rw [hιe]; exact hrange z)
  have hθ : ∀ z i j, ι (cornerVal (θ z i j)) =
      a * MonoidAlgebra.of R G (g i) * cornerVal z * MonoidAlgebra.of R G (g j)⁻¹ * a := by
    intro z i j
    rw [hθ']
    change MonoidAlgebra.of R G (g 0)⁻¹ * a * MonoidAlgebra.of R G (g i) * cornerVal z *
      (MonoidAlgebra.of R G (g j)⁻¹ * a * MonoidAlgebra.of R G (g 0)) = _
    rw [hg₁, inv_one, map_one, one_mul, mul_one]
    simp only [mul_assoc]
  refine ⟨hO, hT, hcenter, θ, fun r z z' hz i j => ?_, hθ⟩
  apply hι
  rw [hιsmul, hθ, hθ, hz]
  simp only [mul_smul_comm, smul_mul_assoc]

end Elementary

section Hertweck

variable {G : Type} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]

/-- The natural map `ρ₁ : G/N₁ → G/(N₁N₂)`. -/
def rho₁ : G ⧸ N₁ →* G ⧸ (N₁ ⊔ N₂) :=
  QuotientGroup.map N₁ (N₁ ⊔ N₂) (MonoidHom.id G) (fun _ hx => Subgroup.mem_sup_left hx)

/-- The natural map `ρ₂ : G/N₂ → G/(N₁N₂)`. -/
def rho₂ : G ⧸ N₂ →* G ⧸ (N₁ ⊔ N₂) :=
  QuotientGroup.map N₂ (N₁ ⊔ N₂) (MonoidHom.id G) (fun _ hx => Subgroup.mem_sup_right hx)

/-- The twisted pullback `H = {(x, y) ∈ G/N₁ × G/N₂ : σ(ρ₁ x) = ρ₂ y}`. -/
def twistedPullback (σ : (G ⧸ (N₁ ⊔ N₂)) ≃* (G ⧸ (N₁ ⊔ N₂))) :
    Subgroup ((G ⧸ N₁) × (G ⧸ N₂)) :=
  MonoidHom.eqLocus
    ((σ.toMonoidHom.comp (rho₁ N₁ N₂)).comp (MonoidHom.fst _ _))
    ((rho₂ N₁ N₂).comp (MonoidHom.snd _ _))

/-- The (⇐) direction of Proposition 2.4. It needs neither finiteness nor the hypotheses
on kernels of surjections. -/
theorem hertweck_16_14_mpr (σ : (G ⧸ (N₁ ⊔ N₂)) ≃* (G ⧸ (N₁ ⊔ N₂)))
    (hint : N₁ ⊓ N₂ = ⊥)
    (h : ∃ (φ₁ : (G ⧸ N₁) ≃* (G ⧸ N₁)) (φ₂ : (G ⧸ N₂) ≃* (G ⧸ N₂))
        (ψ₁ ψ₂ : (G ⧸ (N₁ ⊔ N₂)) ≃* (G ⧸ (N₁ ⊔ N₂))),
        (∀ x, rho₁ N₁ N₂ (φ₁ x) = ψ₁ (rho₁ N₁ N₂ x)) ∧
        (∀ y, rho₂ N₁ N₂ (φ₂ y) = ψ₂ (rho₂ N₁ N₂ y)) ∧
        σ = ψ₁.symm.trans ψ₂) :
    Nonempty (G ≃* twistedPullback N₁ N₂ σ) := by
  obtain ⟨φ₁, φ₂, ψ₁, ψ₂, h₁, h₂, rfl⟩ := h
  let F : G →* (G ⧸ N₁) × (G ⧸ N₂) :=
    (φ₁.toMonoidHom.comp (QuotientGroup.mk' N₁)).prod
      (φ₂.toMonoidHom.comp (QuotientGroup.mk' N₂))
  have hF : ∀ g, F g ∈ twistedPullback N₁ N₂ (ψ₁.symm.trans ψ₂) := by
    intro g
    change ψ₂ (ψ₁.symm (rho₁ N₁ N₂ (φ₁ (g : G ⧸ N₁)))) = rho₂ N₁ N₂ (φ₂ (g : G ⧸ N₂))
    rw [h₁, h₂, MulEquiv.symm_apply_apply]
    rfl
  refine ⟨MulEquiv.ofBijective (F.codRestrict _ hF) ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    have hg' : F g = 1 := congrArg Subtype.val hg
    have a₁ : φ₁ (g : G ⧸ N₁) = 1 := congrArg Prod.fst hg'
    have a₂ : φ₂ (g : G ⧸ N₂) = 1 := congrArg Prod.snd hg'
    rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff] at a₁ a₂
    have : g ∈ N₁ ⊓ N₂ := ⟨a₁, a₂⟩
    rwa [hint, Subgroup.mem_bot] at this
  · rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ₁.symm x)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (φ₂.symm y)
    have hx : φ₁ (a : G ⧸ N₁) = x := by rw [ha, MulEquiv.apply_symm_apply]
    have hy : φ₂ (b : G ⧸ N₂) = y := by rw [hb, MulEquiv.apply_symm_apply]
    subst hx hy
    change ψ₂ (ψ₁.symm (rho₁ N₁ N₂ (φ₁ (a : G ⧸ N₁)))) =
      rho₂ N₁ N₂ (φ₂ (b : G ⧸ N₂)) at hxy
    rw [h₁, h₂, MulEquiv.symm_apply_apply] at hxy
    have hab : (a : G ⧸ (N₁ ⊔ N₂)) = (b : G ⧸ (N₁ ⊔ N₂)) := ψ₂.injective hxy
    obtain ⟨n₁, hn₁, n₂, hn₂, hn⟩ :=
      Subgroup.mem_sup_of_normal_right.mp (QuotientGroup.eq.mp hab)
    have e₁ : ((a * n₁ : G) : G ⧸ N₁) = (a : G ⧸ N₁) :=
      QuotientGroup.mk_mul_of_mem a hn₁
    have e₂ : ((a * n₁ : G) : G ⧸ N₂) = (b : G ⧸ N₂) := by
      rw [QuotientGroup.eq]
      have : (a * n₁)⁻¹ * b = n₂ := by
        rw [mul_inv_rev, mul_assoc, ← hn, inv_mul_cancel_left]
      rwa [this]
    refine ⟨a * n₁, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact congrArg φ₁ e₁
    · exact congrArg φ₂ e₂

/-- A surjection `f : G → G/N` with kernel `N` induces an automorphism of `G/N`. -/
theorem exists_mulEquiv_of_ker_eq (N : Subgroup G) [N.Normal] (f : G →* G ⧸ N)
    (hf : Function.Surjective f) (hk : f.ker = N) :
    ∃ φ : (G ⧸ N) ≃* (G ⧸ N), ∀ g : G, φ (g : G ⧸ N) = f g := by
  refine ⟨MulEquiv.ofBijective (QuotientGroup.lift N f hk.ge) ⟨?_, ?_⟩, fun g => rfl⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg : g ∈ f.ker := hx
    rw [hk] at hg
    exact (QuotientGroup.eq_one_iff g).mpr hg
  · intro y
    obtain ⟨g, hg⟩ := hf y
    exact ⟨(g : G ⧸ N), hg⟩

/-- Proposition 2.4 (`prop:16.14`, Hertweck's Lemma 16.14, maps on the left).
If `N₁ ∩ N₂ = 1` and every surjection `G → G/Nᵢ` has kernel `Nᵢ`, then `G ≅ H` iff
`σ = φ̄₂ ∘ φ̄₁⁻¹` for automorphisms `φᵢ` of `G/Nᵢ` inducing `φ̄ᵢ` on `G/N₁N₂`.

Formulation: "`φᵢ` induces `φ̄ᵢ`" is written as `ρᵢ ∘ φᵢ = φ̄ᵢ ∘ ρᵢ`, which
avoids talking about `φᵢ` preserving `N₁N₂/Nᵢ` (it is equivalent since `ρᵢ` is onto). -/
theorem hertweck_16_14 [Finite G] (σ : (G ⧸ (N₁ ⊔ N₂)) ≃* (G ⧸ (N₁ ⊔ N₂)))
    (hint : N₁ ⊓ N₂ = ⊥)
    (hker₁ : ∀ f : G →* G ⧸ N₁, Function.Surjective f → f.ker = N₁)
    (hker₂ : ∀ f : G →* G ⧸ N₂, Function.Surjective f → f.ker = N₂) :
    Nonempty (G ≃* twistedPullback N₁ N₂ σ) ↔
      ∃ (φ₁ : (G ⧸ N₁) ≃* (G ⧸ N₁)) (φ₂ : (G ⧸ N₂) ≃* (G ⧸ N₂))
        (ψ₁ ψ₂ : (G ⧸ (N₁ ⊔ N₂)) ≃* (G ⧸ (N₁ ⊔ N₂))),
        (∀ x, rho₁ N₁ N₂ (φ₁ x) = ψ₁ (rho₁ N₁ N₂ x)) ∧
        (∀ y, rho₂ N₁ N₂ (φ₂ y) = ψ₂ (rho₂ N₁ N₂ y)) ∧
        σ = ψ₁.symm.trans ψ₂ := by
  refine ⟨?_, hertweck_16_14_mpr N₁ N₂ σ hint⟩
  rintro ⟨θ⟩
  have hr₁ : Function.Surjective (rho₁ N₁ N₂) := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨(g : G ⧸ N₁), rfl⟩
  have hr₂ : Function.Surjective (rho₂ N₁ N₂) := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨(g : G ⧸ N₂), rfl⟩
  let f₁ : G →* G ⧸ N₁ :=
    ((MonoidHom.fst _ _).comp (twistedPullback N₁ N₂ σ).subtype).comp θ.toMonoidHom
  let f₂ : G →* G ⧸ N₂ :=
    ((MonoidHom.snd _ _).comp (twistedPullback N₁ N₂ σ).subtype).comp θ.toMonoidHom
  have hf : ∀ g, σ (rho₁ N₁ N₂ (f₁ g)) = rho₂ N₁ N₂ (f₂ g) := fun g => (θ g).2
  have hs₁ : Function.Surjective f₁ := fun x => by
    obtain ⟨y, hy⟩ := hr₂ (σ (rho₁ N₁ N₂ x))
    obtain ⟨g, hg⟩ := θ.surjective ⟨(x, y), hy.symm⟩
    exact ⟨g, congrArg (fun h => (Subtype.val h).1) hg⟩
  have hs₂ : Function.Surjective f₂ := fun y => by
    obtain ⟨x, hx⟩ := hr₁ (σ.symm (rho₂ N₁ N₂ y))
    have hxy : σ (rho₁ N₁ N₂ x) = rho₂ N₁ N₂ y := by rw [hx, MulEquiv.apply_symm_apply]
    obtain ⟨g, hg⟩ := θ.surjective ⟨(x, y), hxy⟩
    exact ⟨g, congrArg (fun h => (Subtype.val h).2) hg⟩
  have hk₁ := hker₁ f₁ hs₁
  have hk₂ := hker₂ f₂ hs₂
  obtain ⟨φ₁, hφ₁⟩ := exists_mulEquiv_of_ker_eq N₁ f₁ hs₁ hk₁
  obtain ⟨φ₂, hφ₂⟩ := exists_mulEquiv_of_ker_eq N₂ f₂ hs₂ hk₂
  have hle : N₁ ⊔ N₂ ≤ ((rho₁ N₁ N₂).comp f₁).ker := by
    refine sup_le (fun n hn => ?_) (fun n hn => ?_)
    · have h1 : f₁ n = 1 := by rwa [← MonoidHom.mem_ker, hk₁]
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h1, map_one]
    · have h2 : f₂ n = 1 := by rwa [← MonoidHom.mem_ker, hk₂]
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      apply σ.injective
      rw [hf, h2, map_one, map_one]
  let p : (G ⧸ (N₁ ⊔ N₂)) →* (G ⧸ (N₁ ⊔ N₂)) :=
    QuotientGroup.lift (N₁ ⊔ N₂) ((rho₁ N₁ N₂).comp f₁) hle
  have hps : Function.Surjective p := fun x => by
    obtain ⟨g, hg⟩ := (hr₁.comp hs₁) x
    exact ⟨(g : G ⧸ (N₁ ⊔ N₂)), hg⟩
  -- Finiteness is used here: a surjective endomorphism of a finite group is injective.
  let ψ₁ : (G ⧸ (N₁ ⊔ N₂)) ≃* (G ⧸ (N₁ ⊔ N₂)) :=
    MulEquiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hps, hps⟩
  refine ⟨φ₁, φ₂, ψ₁, ψ₁.trans σ, fun x => ?_, fun y => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hφ₁]
    rfl
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hφ₂, ← hf]
    rfl
  · ext x
    change σ x = σ (ψ₁ (ψ₁.symm x))
    rw [MulEquiv.apply_symm_apply]

/- Hertweck's gluing principle (`odd-iso-lean`'s Proposition 2.5) is not used by this paper,
so it is omitted. -/

end Hertweck

section OddOrder

variable {G : Type} [Group G] [Fintype G]

/- Theorem 2.5 (`thm:SA`, strong approximation, Swan's form): if `A` satisfies Eichler's
condition then `A¹` is dense in `J¹`. Not formalized (Mathlib has no reduced norms): what
Theorem 7.3 needs is proved directly in `Glob/Approx.lean` and `Glob/Global.lean`, without
axioms or extra hypotheses. -/

omit [Fintype G] in
/-- In a group of odd order, only `1` is its own inverse. -/
theorem inv_ne_self_of_odd (hodd : Odd (Nat.card G)) {g : G} (hg : g ≠ 1) : g⁻¹ ≠ g := by
  intro h
  apply hg
  have h2 : g ^ 2 = 1 := by
    rw [pow_two]
    exact mul_eq_one_iff_inv_eq.mpr h
  have hd : orderOf g ∣ Nat.gcd 2 (Nat.card G) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_natCard g)
  rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.mpr hodd)] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

omit [Fintype G] in
/-- Pairing `g` with `g⁻¹`: if `s` is closed under inversion and contains no `g = g⁻¹`,
the sum over `s` of an inversion-invariant, integral-valued function is twice an
algebraic integer. -/
theorem sum_eq_two_mul_integral (f : G → ℂ) (hf : ∀ g, f g⁻¹ = f g)
    (hint : ∀ g, IsIntegral ℤ (f g)) (s : Finset G) :
    (∀ g ∈ s, g⁻¹ ∈ s) → (∀ g ∈ s, g⁻¹ ≠ g) →
      ∃ α : ℂ, IsIntegral ℤ α ∧ ∑ g ∈ s, f g = 2 * α := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hinv hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · exact ⟨0, isIntegral_zero, by simp⟩
    · have hg' : g⁻¹ ∈ s.erase g := Finset.mem_erase.mpr ⟨hne g hg, hinv g hg⟩
      have hss : (s.erase g).erase g⁻¹ ⊂ s :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hg)
      obtain ⟨α, hα, hsum⟩ := ih _ hss
        (fun x hx => by
          simp only [Finset.mem_erase] at hx ⊢
          refine ⟨fun h => hx.2.1 (inv_injective h), fun h => hx.1 ?_, hinv x hx.2.2⟩
          rw [← h, inv_inv])
        (fun x hx => hne x (hss.subset hx))
      refine ⟨f g + α, (hint g).add hα, ?_⟩
      rw [← Finset.add_sum_erase _ _ hg, ← Finset.add_sum_erase _ _ hg', hsum, hf]
      ring

/-- An odd natural number is not twice an algebraic integer. -/
theorem not_odd_of_eq_two_mul {n : ℕ} (hn : Odd n) {γ : ℂ} (hγ : IsIntegral ℤ γ)
    (h : (n : ℂ) = 2 * γ) : False := by
  have hq : algebraMap ℚ ℂ ((n : ℚ) / 2) = γ := by
    rw [eq_ratCast]
    push_cast
    rw [h]
    ring
  rw [← hq, isIntegral_algebraMap_iff] at hγ
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hγ
  rw [eq_intCast] at hm
  have h2 : (n : ℚ) = 2 * (m : ℚ) := by
    rw [hm]
    ring
  have h3 : (n : ℤ) = 2 * m := by exact_mod_cast h2
  obtain ⟨k, hk⟩ := hn
  omega

/-- If a simple `V` has a nonzero invariant vector, then `G` acts trivially on `V`. -/
theorem rho_eq_one_of_invariant (V : FDRep ℂ G) [Simple V]
    (v : V) (hv : v ∈ Representation.invariants V.ρ) (hv0 : v ≠ 0) (g : G) :
    V.ρ g = 1 := by
  let T : V →ₗ[ℂ] V := ∑ h : G, V.ρ h
  have hl : ∀ a : G, V.ρ a * T = T := fun a => by
    change V.ρ a * ∑ h : G, V.ρ h = ∑ h : G, V.ρ h
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun h => (map_mul V.ρ a h).symm
  have hr : ∀ a : G, T * V.ρ a = T := fun a => by
    change (∑ h : G, V.ρ h) * V.ρ a = ∑ h : G, V.ρ h
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun h => (map_mul V.ρ h a).symm
  obtain ⟨c, hc⟩ := schur_scalar V T (fun a => (hr a).trans (hl a).symm)
  have hTv : T v = (Fintype.card G : ℂ) • v := by
    change (∑ h : G, V.ρ h) v = _
    rw [LinearMap.sum_apply, Finset.sum_congr rfl (fun h _ => hv h), Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hc, zero_smul, LinearMap.zero_apply] at hTv
    exact smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hv0 hTv.symm
  have h1 : V.ρ g * (c • (1 : V →ₗ[ℂ] V)) = c • (1 : V →ₗ[ℂ] V) := by
    have h := hl g
    rw [hc] at h
    exact h
  rw [mul_smul_comm, mul_one] at h1
  exact smul_right_injective _ hc0 h1

open scoped ComplexOrder Matrix in
/-- `χ(g⁻¹)` is the complex conjugate of `χ(g)`. In matrix form, `P = Σ_h M(h)ᴴ M(h)` is
positive definite and `M(g)ᴴ P M(g) = P`, so `M(g⁻¹)` is conjugate to `M(g)ᴴ`. -/
theorem character_inv_eq_star (V : FDRep ℂ G) (g : G) :
    V.character g⁻¹ = star (V.character g) := by
  classical
  let b := Module.finBasis ℂ V
  let M : G → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun h => LinearMap.toMatrix b b (V.ρ h)
  have hM1 : M 1 = 1 := by
    change LinearMap.toMatrix b b (V.ρ 1) = 1
    rw [map_one]
    exact LinearMap.toMatrix_one b
  have hMm : ∀ x y, M (x * y) = M x * M y := fun x y => by
    change LinearMap.toMatrix b b (V.ρ (x * y)) = _
    rw [map_mul]
    exact LinearMap.toMatrix_mul b _ _
  have htr : ∀ h, V.character h = (M h).trace := fun h =>
    LinearMap.trace_eq_matrix_trace ℂ b (V.ρ h)
  let P := ∑ h : G, (M h)ᴴ * M h
  have hP : P.PosDef := by
    change (∑ h : G, (M h)ᴴ * M h).PosDef
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), hM1,
      Matrix.conjTranspose_one, one_mul]
    exact Matrix.PosDef.one.add_posSemidef
      (Matrix.posSemidef_sum _ fun h _ => Matrix.posSemidef_conjTranspose_mul_self (M h))
  have hinvP : (M g)ᴴ * P * M g = P := by
    change (M g)ᴴ * (∑ h : G, (M h)ᴴ * M h) * M g = ∑ h : G, (M h)ᴴ * M h
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    change _ = (M (h * g))ᴴ * M (h * g)
    rw [hMm, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hcomm : P * M g⁻¹ = (M g)ᴴ * P := by
    conv_lhs => rw [← hinvP]
    rw [Matrix.mul_assoc, ← hMm, mul_inv_cancel, hM1, Matrix.mul_one]
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hMg : M g⁻¹ = P⁻¹ * ((M g)ᴴ * P) := by
    rw [← hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
  rw [htr, htr, hMg, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P hdet, Matrix.mul_one, Matrix.trace_conjTranspose]

/-- Lemma 2.6 (`lem:odd`), first part (Burnside): in a group of odd order the trivial
character is the only real-valued irreducible character.
Formulation: "real-valued" as `star (χ g) = χ g` for all `g`; "trivial" as `χ = 1`
pointwise. The remaining parts of Lemma 2.6 (centres totally imaginary, Eichler's condition)
are not needed for the main theorem and are not formalized. -/
theorem lem_odd_burnside (hodd : Odd (Nat.card G)) (V : FDRep ℂ G) [Simple V]
    (hreal : ∀ g, star (V.character g) = V.character g) :
    ∀ g, V.character g = 1 := by
  classical
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hN
  have hinv : ∀ g, V.character g⁻¹ = V.character g := fun g =>
    (character_inv_eq_star V g).trans (hreal g)
  have horth : ∑ g : G, V.character g * V.character g⁻¹ = (Nat.card G : ℂ) := by
    have h := FDRep.char_orthonormal V V
    rw [ite_eq_left ⟨Iso.refl V⟩, inv_mul_eq_iff_eq_mul₀ hN] at h
    rw [h]
    simp
  by_cases hfix : ∃ v : V, v ∈ Representation.invariants V.ρ ∧ v ≠ 0
  · -- `V` is trivial, and orthonormality gives `χ(1)² = 1`.
    obtain ⟨v, hv, hv0⟩ := hfix
    have hχ : ∀ g, V.character g = (Module.finrank ℂ V : ℂ) := fun g => by
      rw [← FDRep.char_one]
      unfold FDRep.character
      rw [rho_eq_one_of_invariant V v hv hv0 g, map_one V.ρ]
    have h1 : (Nat.card G : ℂ) *
        ((Module.finrank ℂ V : ℂ) * (Module.finrank ℂ V : ℂ)) = (Nat.card G : ℂ) * 1 := by
      rw [mul_one]
      conv_rhs => rw [← horth]
      simp only [hχ]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    have h2 := mul_left_cancel₀ hN h1
    have h3 : Module.finrank ℂ V * Module.finrank ℂ V = 1 := by exact_mod_cast h2
    have h4 : Module.finrank ℂ V = 1 := Nat.eq_one_of_mul_eq_one_left h3
    intro g
    rw [hχ, h4, Nat.cast_one]
  · -- No invariants: `χ(1) = -2α` and `|G| = χ(1)² + 2β`, so `|G|` is even.
    exfalso
    have hbot : Module.finrank ℂ (Representation.invariants V.ρ) = 0 := by
      have : Subsingleton (Representation.invariants V.ρ) := by
        refine subsingleton_of_forall_eq 0 fun w => ?_
        by_contra hw
        exact hfix ⟨w.1, w.2, fun h => hw (Subtype.ext h)⟩
      exact Module.finrank_zero_of_subsingleton
    have hsum : ∑ g : G, V.character g = 0 := by
      have h := FDRep.average_char_eq_finrank_invariants V
      rw [hbot, Nat.cast_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hN)
    have hs1 : ∀ g ∈ Finset.univ.erase (1 : G), g⁻¹ ∈ Finset.univ.erase (1 : G) :=
      fun g hg => Finset.mem_erase.mpr
        ⟨inv_ne_one.mpr (Finset.ne_of_mem_erase hg), Finset.mem_univ _⟩
    have hs2 : ∀ g ∈ Finset.univ.erase (1 : G), g⁻¹ ≠ g :=
      fun g hg => inv_ne_self_of_odd hodd (Finset.ne_of_mem_erase hg)
    obtain ⟨α, hα, hαs⟩ := sum_eq_two_mul_integral (fun g => V.character g) hinv
      (fun g => V.isIntegral_character g) _ hs1 hs2
    obtain ⟨β, hβ, hβs⟩ := sum_eq_two_mul_integral
      (fun g => V.character g * V.character g⁻¹)
      (fun g => by rw [inv_inv, mul_comm])
      (fun g => (V.isIntegral_character g).mul (V.isIntegral_character g⁻¹)) _ hs1 hs2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), hαs] at hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), hβs, inv_one] at horth
    have hd : V.character 1 = -(2 * α) := eq_neg_of_add_eq_zero_left hsum
    refine not_odd_of_eq_two_mul hodd (γ := α * α + α * α + β)
      (((hα.mul hα).add (hα.mul hα)).add hβ) ?_
    rw [← horth, hd]
    ring

end OddOrder

end OddIso

end
