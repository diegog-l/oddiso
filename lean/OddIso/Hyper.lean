module

public import Mathlib
public import OddIso.Eps

@[expose] public section

/-!
# Lemma 4.2(b), (c) of the paper: hyperplane idempotents

Let `F` be a finite field (in the paper `F = ℤ/p`), `V` a finite `F`-vector space and
`G` a finite group with a **surjective** homomorphism `π : G → V` (written
`π : G →* Multiplicative V`). For a subspace `W ≤ V` put `ε(W) = ε_{π⁻¹ W}` (`epsComap`) and,
for a hyperplane `H` (the kernel of a non-zero linear functional, `IsHyperplane`),
`η_H = ε(H) - ε(V)` (`etaComap`; note `ε(V) = ε_G`). Then (paper, Lemma 4.2(b)):

* `etaComap_idem`: `η_H` is idempotent;
* `etaComap_mul_of_ne`: `η_H η_{H'} = 0` for distinct hyperplanes;
* `epsComap_eq_sum`: `ε(K) = ε(V) + Σ_{H ⊇ K} η_H`, the sum over the hyperplanes containing `K`
  (a `Finset` sum over `hyperplanes F V`);
* `epsComap_sub_eq_sum`: `ε(K) - ε(L) = Σ_{H ⊇ K, L ⊄ H} η_H` for `K ≤ L`;
* `etaComap_injective`: `η_H` determines `H`;
* `epsComap_central`: `ε(W)` is central in `ℚG`.

The same results for an **injective** homomorphism `ι : V → G` and `ε(W) = ε_{ι(W)}`
(`epsMap`, `etaMap` with `ε(V) = ε_{ι(V)}`; `etaMap_idem`, `etaMap_mul_of_ne`, `epsMap_eq_sum`,
`epsMap_sub_eq_sum`, `sum_etaMap_eq`, `etaMap_injective`, `epsMap_commute`) are obtained by
pushing forward along the inclusion `ι(V) → G` (`mapDomain_epsIdem`).

The sum formula is proved by comparing coefficients for `K = 0`, which is a counting identity
over the non-zero linear functionals (each hyperplane is the kernel of exactly `|F| - 1` of them,
`card_dual_eq`, `card_ker_eval_mul`), and then multiplying by `ε(K)`.

Lemma 4.2(c) (`IsHyperplane.sub_mem_of_pow_eq_one`): a linear endomorphism `g` of a
`ℤ/r`-vector space with `g ^ (r ^ n) = 1` that maps a hyperplane `H` into itself acts trivially
on `V / H`, i.e. `g v - v ∈ H`. Group-ring form (`sub_mem_of_conj_etaMap_eq`): if `x ∈ G` acts
on `ι(V)` by conjugation through `φ` with `φ ^ (r ^ n) = 1` and `x⁻¹ η_H x = η_H`, then
`φ v - v ∈ H`; this uses `conj_etaMap` (`x⁻¹ η_H x = η_{φ H}`) and `etaMap_injective`.

Companion (`IsHyperplane.mem_range_algebraMap_of_smul_mem`): if `V` is a vector space over a
field `K` with `Algebra (ZMod r) K` (e.g. `K = GaloisField r n`), viewed as a `ℤ/r`-space by
restriction of scalars (`[Module (ZMod r) V] [IsScalarTower (ZMod r) K V]`, e.g.
`Module.compHom V (algebraMap (ZMod r) K)` with `IsScalarTower.of_algebraMap_smul`), and
`c ∈ K` maps a `ℤ/r`-hyperplane into itself, then `c ∈ ℤ/r` (and so `c ^ r = c`,
`IsHyperplane.pow_eq_self_of_smul_mem`).
-/

noncomputable section

namespace OddIso

open MonoidAlgebra

/-! ### More generic facts on `ε_L` -/

section EpsMore

variable {G : Type} [Group G] [Finite G]

open scoped Classical in
/-- The coefficients of `ε_L`: `|L|⁻¹` on `L`, `0` outside. -/
theorem epsIdem_coeff (L : Subgroup G) (g : G) :
    (epsIdem L).coeff g = if g ∈ L then ((Nat.card L : ℚ))⁻¹ else 0 := by
  classical
  let _ := Fintype.ofFinite L
  unfold epsIdem
  simp only [coeff_smul_apply, coeff_sum, Finsupp.finsetSum_apply, of_apply, coeff_single,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs with hg
  · rw [Fintype.sum_eq_single ⟨g, hg⟩ (fun x hx => ite_eq_right (fun h => hx (Subtype.ext h))),
      ite_eq_left rfl, mul_one]
  · rw [Finset.sum_eq_zero (fun (x : L) _ => ite_eq_right (fun (h : (x : G) = g) => hg (h ▸ x.2))),
      mul_zero]

/-- For a normal subgroup `A`: `ε_A ε_B = ε_C` whenever `A, B ≤ C ⊆ A B`. -/
theorem epsIdem_mul_eq_of_normal (A B C : Subgroup G) [A.Normal] (hA : A ≤ C) (hB : B ≤ C)
    (hC : ∀ c ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = c) :
    epsIdem A * epsIdem B = epsIdem C := by
  set e := epsIdem A * epsIdem B
  have habs : ∀ x ∈ C, e * MonoidAlgebra.of ℚ G x = e := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hC x hx
    have h1 : e * MonoidAlgebra.of ℚ G a = e := by
      rw [show e = epsIdem B * epsIdem A from epsIdem_central A _, mul_assoc,
        epsIdem_mul_of_mem A ha]
    rw [map_mul, ← mul_assoc, h1, mul_assoc, epsIdem_mul_of_mem B hb]
  calc e = e * epsIdem C := (mul_epsIdem_of_absorb _ e habs).symm
    _ = epsIdem A * (epsIdem B * epsIdem C) := mul_assoc _ _ _
    _ = epsIdem C := by rw [epsIdem_mul_of_le_sub B _ hB, epsIdem_mul_of_le_sub A _ hA]

/-- Transport of `ε_L` along an injective group homomorphism. -/
theorem mapDomain_epsIdem {G' : Type} [Group G'] [Finite G'] (f : G →* G')
    (hf : Function.Injective f) (L : Subgroup G) :
    mapDomain f (epsIdem L) = epsIdem (L.map f) := by
  let _ := Fintype.ofFinite L
  have hL : ∀ y, y ∈ L.map f ↔ ∃ x : L, f x = y := by
    intro y
    simp [Subgroup.mem_map]
  rw [epsIdem_eq_sum (L.map f) (fun x : L => f x) (hf.comp Subtype.val_injective) hL]
  show mapDomainAlgHom ℚ ℚ f (epsIdem L) = _
  unfold epsIdem
  rw [map_smul, map_sum, Nat.card_eq_fintype_card]
  simp only [mapDomainAlgHom_apply, of_apply, mapDomain_single]

/-- Conjugation: `x⁻¹ ε_L x = ε_{x⁻¹ L x}`. -/
theorem conj_epsIdem (L : Subgroup G) (x : G) :
    MonoidAlgebra.of ℚ G x⁻¹ * epsIdem L * MonoidAlgebra.of ℚ G x =
      epsIdem (L.map (MulAut.conj x⁻¹).toMonoidHom) := by
  rw [← mapDomain_epsIdem _ (MulAut.conj x⁻¹).injective L]
  show _ = mapDomainAlgHom ℚ ℚ (MulAut.conj x⁻¹).toMonoidHom (epsIdem L)
  let _ := Fintype.ofFinite L
  unfold epsIdem
  rw [map_smul, map_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← map_mul, ← map_mul]
  simp [mapDomainAlgHom_apply]

end EpsMore

/-! ### Hyperplanes -/

section Hyperplanes

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `H` is a hyperplane: the kernel of a non-zero linear functional. -/
def IsHyperplane (H : Submodule F V) : Prop :=
  ∃ f : Module.Dual F V, f ≠ 0 ∧ LinearMap.ker f = H

theorem dual_exists_apply_ne_zero {f : Module.Dual F V} (hf : f ≠ 0) : ∃ w, f w ≠ 0 := by
  by_contra! h
  exact hf (LinearMap.ext h)

theorem dual_surjective_of_ne_zero {f : Module.Dual F V} (hf : f ≠ 0) :
    Function.Surjective f := by
  obtain ⟨w, hw⟩ := dual_exists_apply_ne_zero hf
  intro c
  refine ⟨(c / f w) • w, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]

/-- Two functionals with `ker f ≤ ker g` and `f ≠ 0` are proportional. -/
theorem dual_exists_eq_smul_of_ker_le {f g : Module.Dual F V} (hf : f ≠ 0)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ c : F, g = c • f := by
  obtain ⟨w, hw⟩ := dual_exists_apply_ne_zero hf
  refine ⟨g w / f w, LinearMap.ext fun v => ?_⟩
  have hv : v - (f v / f w) • w ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have h2 := h hv
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
  rw [LinearMap.smul_apply, smul_eq_mul, h2]
  field_simp

theorem IsHyperplane.ne_top {H : Submodule F V} (hH : IsHyperplane H) : H ≠ ⊤ := by
  obtain ⟨f, hf, rfl⟩ := hH
  exact fun h => hf (LinearMap.ker_eq_top.1 h)

/-- A subspace not contained in a hyperplane `H` spans `V` together with `H`. -/
theorem IsHyperplane.sup_eq_top {H K : Submodule F V} (hH : IsHyperplane H) (hK : ¬ K ≤ H) :
    K ⊔ H = ⊤ := by
  obtain ⟨f, -, rfl⟩ := hH
  obtain ⟨w, hwK, hwH⟩ := IsConcreteLE.not_le_iff_exists.1 hK
  rw [LinearMap.mem_ker] at hwH
  refine eq_top_iff.2 fun v _ => Submodule.mem_sup.2
    ⟨(f v / f w) • w, K.smul_mem _ hwK, v - (f v / f w) • w, ?_, by abel⟩
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwH, sub_self]

/-- Hyperplanes are maximal. -/
theorem IsHyperplane.eq_of_le {H H' : Submodule F V} (hH : IsHyperplane H)
    (hH' : IsHyperplane H') (h : H ≤ H') : H = H' := by
  by_contra hne
  have h1 : ¬ H' ≤ H := fun h' => hne (le_antisymm h h')
  have h2 := hH.sup_eq_top h1
  rw [sup_eq_left.2 h] at h2
  exact hH'.ne_top h2

/-- The kernel of a non-zero functional is a hyperplane. -/
theorem isHyperplane_ker {f : Module.Dual F V} (hf : f ≠ 0) : IsHyperplane (LinearMap.ker f) :=
  ⟨f, hf, rfl⟩

section Finite

variable [Finite F] [Finite V]

variable (F V) in
theorem finite_dual : Finite (Module.Dual F V) :=
  Finite.of_injective (fun f : Module.Dual F V => (f : V → F)) DFunLike.coe_injective

variable (F V) in
theorem finite_setOf_isHyperplane : {H : Submodule F V | IsHyperplane H}.Finite := by
  have := finite_dual F V
  refine (Set.finite_range (fun f : Module.Dual F V => LinearMap.ker f)).subset ?_
  rintro H ⟨f, -, rfl⟩
  exact ⟨f, rfl⟩

variable (F V) in
/-- The (finite) set of hyperplanes of `V`. -/
def hyperplanes : Finset (Submodule F V) :=
  (finite_setOf_isHyperplane F V).toFinset

@[simp]
theorem mem_hyperplanes {H : Submodule F V} : H ∈ hyperplanes F V ↔ IsHyperplane H :=
  Set.Finite.mem_toFinset _

variable [Fintype (Module.Dual F V)]

omit [Finite V] in
open scoped Classical in
/-- Each hyperplane is the kernel of exactly `|F| - 1` functionals. -/
theorem card_filter_ker_eq {H : Submodule F V} (hH : IsHyperplane H) :
    ((Finset.univ.filter (fun g : Module.Dual F V => g ≠ 0)).filter
      (fun g => LinearMap.ker g = H)).card = Nat.card F - 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  obtain ⟨f, hf, rfl⟩ := hH
  have himage : (Finset.univ.filter (fun g : Module.Dual F V => g ≠ 0)).filter
      (fun g => LinearMap.ker g = LinearMap.ker f) =
      (Finset.univ.filter (fun c : F => c ≠ 0)).image (fun c => c • f) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hg, hker⟩
      obtain ⟨c, rfl⟩ := dual_exists_eq_smul_of_ker_le hf hker.symm.le
      exact ⟨c, fun hc => hg (by rw [hc, zero_smul]), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨smul_ne_zero hc hf, LinearMap.ker_smul f c hc⟩
  rw [himage, Finset.card_image_of_injective]
  · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  · intro c c' h
    obtain ⟨w, hw⟩ := dual_exists_apply_ne_zero hf
    have h2 := LinearMap.congr_fun h w
    simp only [LinearMap.smul_apply, smul_eq_mul] at h2
    exact mul_right_cancel₀ hw h2

open scoped Classical in
/-- Summing over hyperplanes, as a sum over non-zero functionals. -/
theorem sum_hyperplanes_mul (φ : Submodule F V → ℚ) :
    ((Nat.card F : ℚ) - 1) * ∑ H ∈ hyperplanes F V, φ H =
      ∑ f ∈ Finset.univ.filter (fun f : Module.Dual F V => f ≠ 0), φ (LinearMap.ker f) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Module.Dual F V => LinearMap.ker f)
    (t := hyperplanes F V)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.1 hf).2]), Finset.sum_const,
      card_filter_ker_eq (mem_hyperplanes.1 hH), nsmul_eq_mul, Nat.cast_pred Finite.card_pos]
  · intro f hf
    exact mem_hyperplanes.2 (isHyperplane_ker (Finset.mem_filter.1 hf).2)

omit [Finite F] [Fintype (Module.Dual F V)] in
/-- `|V*| = |V|`. -/
theorem card_dual_eq : Nat.card (Module.Dual F V) = Nat.card V := by
  have : Module.Finite F V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := F) (V := Module.Dual F V),
    Module.natCard_eq_pow_finrank (K := F) (V := V), Subspace.dual_finrank_eq]

omit [Finite F] in
open scoped Classical in
/-- For `v ≠ 0`, exactly `1/|F|` of the functionals vanish at `v`. -/
theorem card_ker_eval_mul {v : V} (hv : v ≠ 0) :
    (Finset.univ.filter (fun f : Module.Dual F V => f v = 0)).card * Nat.card F =
      Nat.card V := by
  classical
  let ev : Module.Dual F V →+ F :=
    { toFun := fun f => f v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective ev := by
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual F V, f v ≠ 0 := by
      by_contra! h
      exact hv ((Module.forall_dual_apply_eq_zero_iff F v).1 h)
    intro c
    refine ⟨(c / f v) • f, ?_⟩
    show ((c / f v) • f) v = c
    rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hf]
  have h1 := AddSubgroup.card_ker_mul_card_range ev
  rw [AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top, card_dual_eq] at h1
  rw [← h1]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => (AddMonoidHom.mem_ker (f := ev)).symm)

omit [Fintype (Module.Dual F V)] in
open scoped Classical in
/-- The counting identity behind `ε_0 = ε_V + Σ_H η_H`: for `v ∈ V`,
`[v = 0] |V| = 1 + Σ_H ([v ∈ H] |F| - 1)`. -/
theorem sum_hyperplanes_indicator (v : V) :
    (if v = 0 then (Nat.card V : ℚ) else 0) =
      1 + ∑ H ∈ hyperplanes F V, ((if v ∈ H then (Nat.card F : ℚ) else 0) - 1) := by
  classical
  have := finite_dual F V
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite (Module.Dual F V)
  have hq : (1 : ℚ) < Nat.card F := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq1 : (Nat.card F : ℚ) - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
  apply mul_left_cancel₀ hq1
  rw [mul_add, mul_one, sum_hyperplanes_mul]
  simp only [LinearMap.mem_ker]
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
  simp only [LinearMap.zero_apply, ite_true]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← Nat.card_eq_fintype_card, card_dual_eq]
  split_ifs with hv
  · subst hv
    rw [Finset.filter_true_of_mem (fun f _ => map_zero f), Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_dual_eq]
    ring
  · have h := card_ker_eval_mul (F := F) hv
    have h' : ((Finset.univ.filter (fun f : Module.Dual F V => f v = 0)).card : ℚ) *
        Nat.card F = Nat.card V := by exact_mod_cast h
    linear_combination -h'

end Finite

end Hyperplanes

/-! ### The idempotents `ε(W)` and `η_H` for a surjection `π : G → V` -/

section Surjective

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A subspace of `V`, as a subgroup of `Multiplicative V`. -/
def mulSub (W : Submodule F V) : Subgroup (Multiplicative V) :=
  AddSubgroup.toSubgroup W.toAddSubgroup

@[simp]
theorem mem_mulSub {W : Submodule F V} {x : Multiplicative V} :
    x ∈ mulSub W ↔ x.toAdd ∈ W := Iff.rfl

theorem mulSub_mono {W W' : Submodule F V} (h : W ≤ W') : mulSub W ≤ mulSub W' :=
  fun _ hx => h hx

theorem mulSub_top : mulSub (⊤ : Submodule F V) = ⊤ := by
  ext x
  simp

theorem mulSub_bot : mulSub (⊥ : Submodule F V) = ⊥ := by
  ext x
  simp [Subgroup.mem_bot]

theorem index_mulSub_bot : (mulSub (⊥ : Submodule F V)).index = Nat.card V := by
  rw [mulSub_bot, Subgroup.index_bot]
  rfl

theorem IsHyperplane.index_mulSub {H : Submodule F V} (hH : IsHyperplane H) :
    (mulSub H).index = Nat.card F := by
  obtain ⟨f, hf, rfl⟩ := hH
  have h1 : mulSub (LinearMap.ker f) = (AddMonoidHom.toMultiplicative f.toAddMonoidHom).ker := by
    ext x
    simp
  have h2 : Function.Surjective (AddMonoidHom.toMultiplicative f.toAddMonoidHom) :=
    fun c => by
      obtain ⟨v, hv⟩ := dual_surjective_of_ne_zero hf c.toAdd
      exact ⟨Multiplicative.ofAdd v, by simp [hv]⟩
  rw [h1, Subgroup.index_ker, MonoidHom.range_eq_top.2 h2, Subgroup.card_top]
  rfl

variable {G : Type} [Group G] [Finite G]

/-- `ε(W) = ε_{π⁻¹ W}` for a subspace `W` of `V`. -/
def epsComap (π : G →* Multiplicative V) (W : Submodule F V) : MonoidAlgebra ℚ G :=
  epsIdem ((mulSub W).comap π)

/-- `η_H = ε(H) - ε(V)`, where `ε(V) = ε_G`. -/
def etaComap (π : G →* Multiplicative V) (H : Submodule F V) : MonoidAlgebra ℚ G :=
  epsComap π H - epsIdem ⊤

variable (π : G →* Multiplicative V)

theorem epsComap_top : epsComap π (⊤ : Submodule F V) = epsIdem ⊤ := by
  rw [epsComap, mulSub_top, Subgroup.comap_top]

theorem epsComap_bot : epsComap π (⊥ : Submodule F V) = epsIdem π.ker := by
  rw [epsComap, mulSub_bot, MonoidHom.comap_bot]

theorem epsComap_idem (W : Submodule F V) : epsComap π W * epsComap π W = epsComap π W :=
  epsIdem_idem _

/-- `ε(W)` is central in `ℚG` (`π⁻¹ W` is normal, as `V` is abelian). -/
theorem epsComap_central (W : Submodule F V) (z : MonoidAlgebra ℚ G) :
    epsComap π W * z = z * epsComap π W :=
  epsIdem_central _ z

theorem epsComap_mul_of_le {K L : Submodule F V} (h : K ≤ L) :
    epsComap π K * epsComap π L = epsComap π L :=
  epsIdem_mul_of_le_sub _ _ (Subgroup.comap_mono (mulSub_mono h))

theorem epsComap_mul_of_ge {K L : Submodule F V} (h : K ≤ L) :
    epsComap π L * epsComap π K = epsComap π L :=
  epsIdem_mul_of_ge _ _ (Subgroup.comap_mono (mulSub_mono h))

theorem epsComap_mul_top (W : Submodule F V) : epsComap π W * epsIdem ⊤ = epsIdem ⊤ :=
  epsIdem_mul_of_le_sub _ _ le_top

theorem top_mul_epsComap (W : Submodule F V) : epsIdem ⊤ * epsComap π W = epsIdem ⊤ :=
  epsIdem_mul_of_ge _ _ le_top

variable {π}

theorem epsComap_mul_of_sup_eq_top (hπ : Function.Surjective π) {K L : Submodule F V}
    (h : K ⊔ L = ⊤) : epsComap π K * epsComap π L = epsIdem ⊤ := by
  apply epsIdem_mul_eq_of_normal _ _ _ le_top le_top
  intro c _
  have hc : (π c).toAdd ∈ K ⊔ L := h ▸ Submodule.mem_top
  obtain ⟨k, hk, l, hl, hkl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨a, ha⟩ := hπ (Multiplicative.ofAdd k)
  refine ⟨a, ?_, a⁻¹ * c, ?_, mul_inv_cancel_left a c⟩
  · show (π a).toAdd ∈ K
    rw [ha]
    exact hk
  · show (π (a⁻¹ * c)).toAdd ∈ L
    rw [map_mul, map_inv, ha, toAdd_mul, toAdd_inv, toAdd_ofAdd, ← hkl, neg_add_cancel_left]
    exact hl

open scoped Classical in
/-- The coefficients of `ε(W)`: `[V : W] / |G|` on `π⁻¹ W`, `0` outside. -/
theorem epsComap_coeff (hπ : Function.Surjective π) (W : Submodule F V) (g : G) :
    (epsComap π W).coeff g =
      (if (π g).toAdd ∈ W then ((mulSub W).index : ℚ) else 0) / Nat.card G := by
  rw [epsComap, epsIdem_coeff]
  have h1 := Subgroup.card_mul_index ((mulSub W).comap π)
  have h2 : (((mulSub W).comap π).index : ℚ) ≠ 0 := by
    exact_mod_cast Subgroup.index_ne_zero_of_finite
  rw [Subgroup.index_comap_of_surjective _ hπ] at h1 h2
  by_cases hg : (π g).toAdd ∈ W
  · rw [ite_eq_left (show g ∈ (mulSub W).comap π from hg), ite_eq_left hg, ← h1, Nat.cast_mul,
      mul_comm, ← div_div, div_self h2, one_div]
  · rw [ite_eq_right (show g ∉ (mulSub W).comap π from hg), ite_eq_right hg, zero_div]

variable (π)

/-- `η_W` is idempotent (for every subspace `W`). -/
theorem etaComap_idem (W : Submodule F V) : etaComap π W * etaComap π W = etaComap π W := by
  unfold etaComap
  rw [sub_mul, mul_sub, mul_sub, epsComap_idem, epsIdem_idem, epsComap_mul_top,
    top_mul_epsComap]
  abel

/-- `ε(K) η_H = η_H` if `K ≤ H`. -/
theorem epsComap_mul_etaComap_of_le {K H : Submodule F V} (h : K ≤ H) :
    epsComap π K * etaComap π H = etaComap π H := by
  unfold etaComap
  rw [mul_sub, epsComap_mul_of_le π h, epsComap_mul_top]

variable {π}

/-- `ε(K) η_H = 0` if `K ⊄ H`. -/
theorem epsComap_mul_etaComap_of_not_le (hπ : Function.Surjective π) {K H : Submodule F V}
    (hH : IsHyperplane H) (h : ¬ K ≤ H) : epsComap π K * etaComap π H = 0 := by
  unfold etaComap
  rw [mul_sub, epsComap_mul_of_sup_eq_top hπ (hH.sup_eq_top h), epsComap_mul_top, sub_self]

/-- `η_H η_{H'} = 0` for distinct hyperplanes. -/
theorem etaComap_mul_of_ne (hπ : Function.Surjective π) {H H' : Submodule F V}
    (hH : IsHyperplane H) (hH' : IsHyperplane H') (hne : H ≠ H') :
    etaComap π H * etaComap π H' = 0 := by
  have h1 : etaComap π H * etaComap π H' = epsComap π H * etaComap π H' -
      epsComap π (⊤ : Submodule F V) * etaComap π H' := by
    rw [etaComap, sub_mul, epsComap_top]
  rw [h1, epsComap_mul_etaComap_of_not_le hπ hH' (fun h => hne (hH.eq_of_le hH' h)),
    epsComap_mul_etaComap_of_not_le hπ hH' (fun h => hH'.ne_top (top_le_iff.1 h)), sub_self]

/-- The coefficient of `η_H` at `1`. -/
theorem etaComap_coeff_one (hπ : Function.Surjective π) {H : Submodule F V}
    (hH : IsHyperplane H) : (etaComap π H).coeff 1 = ((Nat.card F : ℚ) - 1) / Nat.card G := by
  classical
  rw [etaComap, ← epsComap_top π (F := F), coeff_sub_apply, epsComap_coeff hπ, epsComap_coeff hπ,
    map_one, toAdd_one, ite_eq_left H.zero_mem, ite_eq_left (Submodule.zero_mem _), hH.index_mulSub,
    mulSub_top, Subgroup.index_top, ← sub_div, Nat.cast_one]

variable [Finite F]

theorem etaComap_ne_zero (hπ : Function.Surjective π) {H : Submodule F V}
    (hH : IsHyperplane H) : etaComap π H ≠ 0 := by
  intro h
  have h1 := etaComap_coeff_one hπ hH
  simp only [h, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [eq_comm, div_eq_zero_iff] at h1
  have hq : (1 : ℚ) < Nat.card F := by exact_mod_cast Finite.one_lt_card (α := F)
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rcases h1 with h1 | h1
  · linarith
  · exact hG h1

/-- `η_H` determines the hyperplane `H`. -/
theorem etaComap_injective (hπ : Function.Surjective π) {H H' : Submodule F V}
    (hH : IsHyperplane H) (hH' : IsHyperplane H') (h : etaComap π H = etaComap π H') :
    H = H' := by
  by_contra hne
  have h1 := etaComap_mul_of_ne hπ hH hH' hne
  rw [← h, etaComap_idem] at h1
  exact etaComap_ne_zero hπ hH h1

variable [Finite V]

/-- `ε(0) = ε(V) + Σ_H η_H`, by comparing coefficients. -/
theorem epsComap_bot_eq_sum (hπ : Function.Surjective π) :
    epsComap π (⊥ : Submodule F V) = epsIdem ⊤ + ∑ H ∈ hyperplanes F V, etaComap π H := by
  classical
  ext g
  rw [← epsComap_top π (F := F), coeff_add, Finsupp.add_apply, coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [etaComap, ← epsComap_top π (F := F), coeff_sub_apply, epsComap_coeff hπ]
  rw [Finset.sum_congr rfl (fun H hH => by
    rw [(mem_hyperplanes.1 hH).index_mulSub])]
  simp only [Submodule.mem_bot, Submodule.mem_top, ite_true, index_mulSub_bot, mulSub_top,
    Subgroup.index_top, Nat.cast_one, ← sub_div, ← Finset.sum_div, ← add_div]
  congr 1
  exact sum_hyperplanes_indicator (π g).toAdd

open scoped Classical in
/-- **Lemma 4.2(b)**: `ε(K) = ε(V) + Σ_{H ⊇ K} η_H`, the sum over the hyperplanes containing
`K`. Here `ε(V) = ε_G`. -/
theorem epsComap_eq_sum (hπ : Function.Surjective π) (K : Submodule F V) :
    epsComap π K = epsIdem ⊤ + ∑ H ∈ (hyperplanes F V).filter (K ≤ ·), etaComap π H := by
  calc epsComap π K = epsComap π K * epsComap π ⊥ := by
        rw [epsComap_mul_of_ge π (bot_le : (⊥ : Submodule F V) ≤ K)]
    _ = epsComap π K * (epsIdem ⊤ + ∑ H ∈ hyperplanes F V, etaComap π H) := by
        rw [epsComap_bot_eq_sum hπ]
    _ = epsIdem ⊤ + ∑ H ∈ hyperplanes F V, epsComap π K * etaComap π H := by
        rw [mul_add, Finset.mul_sum, epsComap_mul_top]
    _ = _ := by
        rw [Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun H hH => ?_
        split_ifs with hKH
        · exact epsComap_mul_etaComap_of_le π hKH
        · exact epsComap_mul_etaComap_of_not_le hπ (mem_hyperplanes.1 hH) hKH

open scoped Classical in
/-- `ε(K) - ε(L) = Σ_{H ⊇ K, L ⊄ H} η_H` for `K ≤ L`. -/
theorem epsComap_sub_eq_sum (hπ : Function.Surjective π) {K L : Submodule F V} (hKL : K ≤ L) :
    epsComap π K - epsComap π L =
      ∑ H ∈ (hyperplanes F V).filter (fun H => K ≤ H ∧ ¬ L ≤ H), etaComap π H := by
  rw [epsComap_eq_sum hπ K, epsComap_eq_sum hπ L, add_sub_add_left_eq_sub,
    ← Finset.sum_filter_add_sum_filter_not ((hyperplanes F V).filter (K ≤ ·)) (L ≤ ·),
    Finset.filter_filter, Finset.filter_filter]
  have h : (hyperplanes F V).filter (fun H => K ≤ H ∧ L ≤ H) =
      (hyperplanes F V).filter (L ≤ ·) :=
    Finset.filter_congr fun H _ => ⟨fun h => h.2, fun h => ⟨hKL.trans h, h⟩⟩
  rw [h, add_sub_cancel_left]

/-- The sum of all `η_H` is `ε(0) - ε(V) = ε_{ker π} - ε_G`. -/
theorem sum_etaComap_eq (hπ : Function.Surjective π) :
    ∑ H ∈ hyperplanes F V, etaComap π H = epsIdem π.ker - epsIdem ⊤ := by
  rw [← epsComap_bot π (F := F), epsComap_bot_eq_sum hπ, add_sub_cancel_left]

end Surjective

/-! ### The idempotents `ε(W)` and `η_H` for an injection `ι : V → G` -/

section Injective

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {G : Type} [Group G] [Finite G]

theorem epsIdem_bot : epsIdem (⊥ : Subgroup G) = 1 := by
  rw [epsIdem_eq_sum ⊥ (fun _ : Unit => (1 : G)) (fun _ _ _ => rfl)
    (fun x => by simp [Subgroup.mem_bot, eq_comm])]
  simp [one_def]

/-- `ε(W) = ε_{ι(W)}` for a subspace `W` of `V`. -/
def epsMap (ι : Multiplicative V →* G) (W : Submodule F V) : MonoidAlgebra ℚ G :=
  epsIdem ((mulSub W).map ι)

/-- `η_H = ε(H) - ε(V)`, where `ε(V) = ε_{ι(V)}`. -/
def etaMap (ι : Multiplicative V →* G) (H : Submodule F V) : MonoidAlgebra ℚ G :=
  epsMap ι H - epsIdem ι.range

variable (ι : Multiplicative V →* G)

theorem epsMap_top : epsMap ι (⊤ : Submodule F V) = epsIdem ι.range := by
  rw [epsMap, mulSub_top, MonoidHom.range_eq_map]

theorem epsMap_bot : epsMap ι (⊥ : Submodule F V) = 1 := by
  rw [epsMap, mulSub_bot, Subgroup.map_bot, epsIdem_bot]

theorem epsMap_idem (W : Submodule F V) : epsMap ι W * epsMap ι W = epsMap ι W :=
  epsIdem_idem _

theorem epsMap_mul_of_le {K L : Submodule F V} (h : K ≤ L) :
    epsMap ι K * epsMap ι L = epsMap ι L :=
  epsIdem_mul_of_le_sub _ _ (Subgroup.map_mono (mulSub_mono h))

theorem epsMap_mul_of_ge {K L : Submodule F V} (h : K ≤ L) :
    epsMap ι L * epsMap ι K = epsMap ι L :=
  epsIdem_mul_of_ge _ _ (Subgroup.map_mono (mulSub_mono h))

theorem epsMap_mul_range (W : Submodule F V) : epsMap ι W * epsIdem ι.range = epsIdem ι.range :=
  epsIdem_mul_of_le_sub _ _ (Subgroup.map_le_range ι _)

theorem range_mul_epsMap (W : Submodule F V) : epsIdem ι.range * epsMap ι W = epsIdem ι.range :=
  epsIdem_mul_of_ge _ _ (Subgroup.map_le_range ι _)

/-- `η_W` is idempotent (for every subspace `W`). -/
theorem etaMap_idem (W : Submodule F V) : etaMap ι W * etaMap ι W = etaMap ι W := by
  unfold etaMap
  rw [sub_mul, mul_sub, mul_sub, epsMap_idem, epsIdem_idem, epsMap_mul_range, range_mul_epsMap]
  abel

/-- If `ι(V)` is central in `G`, then `ε(W)` is central in `ℚG`. -/
theorem epsMap_central_of_le_center (h : ι.range ≤ Subgroup.center G) (W : Submodule F V)
    (z : MonoidAlgebra ℚ G) : epsMap ι W * z = z * epsMap ι W :=
  epsIdem_central_of_center _ ((Subgroup.map_le_range ι _).trans h) z

variable {ι}

/-- The surjection `ι(V) → V` inverse to `ι`. -/
def rangeInv (hι : Function.Injective ι) : ι.range →* Multiplicative V :=
  (MonoidHom.ofInjective hι).symm.toMonoidHom

omit [Finite G] in
theorem rangeInv_surjective (hι : Function.Injective ι) : Function.Surjective (rangeInv hι) :=
  (MonoidHom.ofInjective hι).symm.surjective

omit [Finite G] in
theorem map_comap_rangeInv (hι : Function.Injective ι) (W : Submodule F V) :
    ((mulSub W).comap (rangeInv hι)).map ι.range.subtype = (mulSub W).map ι := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨rangeInv hι y, hy, ?_⟩
    have h := MonoidHom.ofInjective_apply hι (x := rangeInv hι y)
    rw [rangeInv, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨v, hv, rfl⟩
    refine ⟨MonoidHom.ofInjective hι v, ?_, MonoidHom.ofInjective_apply hι⟩
    rw [rangeInv, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply]
    exact hv

/-- Pushing forward along `ι(V) → G`. -/
abbrev pushRange (ι : Multiplicative V →* G) :
    MonoidAlgebra ℚ ι.range →ₐ[ℚ] MonoidAlgebra ℚ G :=
  mapDomainAlgHom ℚ ℚ ι.range.subtype

omit [Finite G] in
theorem pushRange_injective (ι : Multiplicative V →* G) : Function.Injective (pushRange ι) := by
  intro a b h
  simp only [pushRange, mapDomainAlgHom_apply] at h
  exact mapDomain_injective Subtype.val_injective h

theorem pushRange_epsComap (hι : Function.Injective ι) (W : Submodule F V) :
    pushRange ι (epsComap (rangeInv hι) W) = epsMap ι W := by
  rw [pushRange, mapDomainAlgHom_apply, epsComap,
    mapDomain_epsIdem _ Subtype.val_injective, map_comap_rangeInv, epsMap]

theorem pushRange_epsIdem_top (ι : Multiplicative V →* G) :
    pushRange ι (epsIdem ⊤) = epsIdem ι.range := by
  rw [pushRange, mapDomainAlgHom_apply, mapDomain_epsIdem _ Subtype.val_injective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem pushRange_etaComap (hι : Function.Injective ι) (H : Submodule F V) :
    pushRange ι (etaComap (rangeInv hι) H) = etaMap ι H := by
  rw [etaComap, map_sub, pushRange_epsComap, pushRange_epsIdem_top, etaMap]

/-- The `ε(W)` commute with each other. -/
theorem epsMap_commute (hι : Function.Injective ι) (K L : Submodule F V) :
    epsMap ι K * epsMap ι L = epsMap ι L * epsMap ι K := by
  rw [← pushRange_epsComap hι, ← pushRange_epsComap hι, ← map_mul, ← map_mul, epsComap_central]

/-- `η_H η_{H'} = 0` for distinct hyperplanes. -/
theorem etaMap_mul_of_ne (hι : Function.Injective ι) {H H' : Submodule F V}
    (hH : IsHyperplane H) (hH' : IsHyperplane H') (hne : H ≠ H') :
    etaMap ι H * etaMap ι H' = 0 := by
  rw [← pushRange_etaComap hι, ← pushRange_etaComap hι, ← map_mul,
    etaComap_mul_of_ne (rangeInv_surjective hι) hH hH' hne, map_zero]

variable [Finite F]

/-- `η_H` determines the hyperplane `H`. -/
theorem etaMap_injective (hι : Function.Injective ι) {H H' : Submodule F V}
    (hH : IsHyperplane H) (hH' : IsHyperplane H') (h : etaMap ι H = etaMap ι H') : H = H' := by
  refine etaComap_injective (rangeInv_surjective hι) hH hH' (pushRange_injective ι ?_)
  rw [pushRange_etaComap, pushRange_etaComap, h]

theorem etaMap_ne_zero (hι : Function.Injective ι) {H : Submodule F V} (hH : IsHyperplane H) :
    etaMap ι H ≠ 0 := by
  rw [← pushRange_etaComap hι]
  intro h
  exact etaComap_ne_zero (rangeInv_surjective hι) hH
    (pushRange_injective ι (h.trans (map_zero _).symm))

variable [Finite V]

open scoped Classical in
/-- **Lemma 4.2(b)**: `ε(K) = ε(V) + Σ_{H ⊇ K} η_H`, the sum over the hyperplanes containing
`K`. Here `ε(V) = ε_{ι(V)}`. -/
theorem epsMap_eq_sum (hι : Function.Injective ι) (K : Submodule F V) :
    epsMap ι K = epsIdem ι.range + ∑ H ∈ (hyperplanes F V).filter (K ≤ ·), etaMap ι H := by
  rw [← pushRange_epsComap hι, epsComap_eq_sum (rangeInv_surjective hι), map_add, map_sum,
    pushRange_epsIdem_top]
  simp only [pushRange_etaComap hι]

open scoped Classical in
/-- `ε(K) - ε(L) = Σ_{H ⊇ K, L ⊄ H} η_H` for `K ≤ L`. -/
theorem epsMap_sub_eq_sum (hι : Function.Injective ι) {K L : Submodule F V} (hKL : K ≤ L) :
    epsMap ι K - epsMap ι L =
      ∑ H ∈ (hyperplanes F V).filter (fun H => K ≤ H ∧ ¬ L ≤ H), etaMap ι H := by
  rw [← pushRange_epsComap hι, ← pushRange_epsComap hι, ← map_sub,
    epsComap_sub_eq_sum (rangeInv_surjective hι) hKL, map_sum]
  simp only [pushRange_etaComap hι]

/-- The sum of all `η_H` is `1 - ε(V) = 1 - ε_{ι(V)}`. -/
theorem sum_etaMap_eq (hι : Function.Injective ι) :
    ∑ H ∈ hyperplanes F V, etaMap ι H = 1 - epsIdem ι.range := by
  classical
  rw [← epsMap_bot ι (F := F), epsMap_eq_sum hι ⊥, add_sub_cancel_left]
  exact Finset.sum_congr (Finset.filter_true_of_mem fun H _ => bot_le).symm fun _ _ => rfl

end Injective

/-! ### Conjugation of `ε(W)` and `η_H` (used with Lemma 4.2(c)) -/

section Conjugation

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {G : Type} [Group G] [Finite G] (ι : Multiplicative V →* G)

/-- If conjugation by `x` acts on `ι(V)` through a linear map `φ`, i.e.
`x⁻¹ ι(v) x = ι(φ v)`, then `x⁻¹ ε(W) x = ε(φ W)`. -/
theorem conj_epsMap (x : G) (φ : V →ₗ[F] V)
    (hφ : ∀ v, x⁻¹ * ι (Multiplicative.ofAdd v) * x = ι (Multiplicative.ofAdd (φ v)))
    (W : Submodule F V) :
    MonoidAlgebra.of ℚ G x⁻¹ * epsMap ι W * MonoidAlgebra.of ℚ G x = epsMap ι (W.map φ) := by
  have h1 : (MulAut.conj x⁻¹).toMonoidHom.comp ι =
      ι.comp (AddMonoidHom.toMultiplicative φ.toAddMonoidHom) := by
    ext v
    simpa [MulAut.conj_apply] using hφ v
  have h2 : (mulSub W).map (AddMonoidHom.toMultiplicative φ.toAddMonoidHom) =
      mulSub (W.map φ) := by
    ext u
    simp only [Subgroup.mem_map, mem_mulSub, Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.toAdd, ha, rfl⟩
    · rintro ⟨y, hy, hyu⟩
      exact ⟨Multiplicative.ofAdd y, hy, by simp [hyu]⟩
  rw [epsMap, conj_epsIdem, epsMap, Subgroup.map_map, h1, ← Subgroup.map_map, h2]

/-- If conjugation by `x` acts on `ι(V)` through a linear automorphism `φ`, then
`x⁻¹ η_H x = η_{φ H}`. -/
theorem conj_etaMap (x : G) (φ : V ≃ₗ[F] V)
    (hφ : ∀ v, x⁻¹ * ι (Multiplicative.ofAdd v) * x = ι (Multiplicative.ofAdd (φ v)))
    (H : Submodule F V) :
    MonoidAlgebra.of ℚ G x⁻¹ * etaMap ι H * MonoidAlgebra.of ℚ G x =
      etaMap ι (H.map (φ : V →ₗ[F] V)) := by
  rw [etaMap, etaMap, ← epsMap_top ι (F := F), mul_sub, sub_mul,
    conj_epsMap ι x (φ : V →ₗ[F] V) hφ, conj_epsMap ι x (φ : V →ₗ[F] V) hφ, Submodule.map_top,
    LinearEquiv.range]

/-- The image of a hyperplane under a linear automorphism is a hyperplane. -/
theorem IsHyperplane.map_linearEquiv {H : Submodule F V} (hH : IsHyperplane H)
    (e : V ≃ₗ[F] V) : IsHyperplane (H.map (e : V →ₗ[F] V)) := by
  obtain ⟨f, hf, rfl⟩ := hH
  refine ⟨f ∘ₗ (e.symm : V →ₗ[F] V), fun h => hf (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h (e v)
  · rw [LinearMap.ker_comp, Submodule.map_equiv_eq_comap_symm]

variable {ι} [Finite F]

/-- If `x` (acting on `ι(V)` as `φ`) fixes `η_H` under conjugation, then `φ H = H`. -/
theorem map_eq_of_conj_etaMap_eq (hι : Function.Injective ι) (x : G) (φ : V ≃ₗ[F] V)
    (hφ : ∀ v, x⁻¹ * ι (Multiplicative.ofAdd v) * x = ι (Multiplicative.ofAdd (φ v)))
    {H : Submodule F V} (hH : IsHyperplane H)
    (h : MonoidAlgebra.of ℚ G x⁻¹ * etaMap ι H * MonoidAlgebra.of ℚ G x = etaMap ι H) :
    H.map (φ : V →ₗ[F] V) = H :=
  etaMap_injective hι (hH.map_linearEquiv φ) hH (by rw [← conj_etaMap ι x φ hφ, h])

end Conjugation

/-! ### Lemma 4.2(c) and the companion on scalars -/

section Stabilizer

variable {r : ℕ} [Fact r.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod r) V]

/-- **Lemma 4.2(c)**: a linear endomorphism `g` of a `ℤ/r`-vector space with `g ^ (r ^ n) = 1`
(e.g. an automorphism of `r`-power order) that maps a hyperplane `H` into itself acts trivially
on `V / H`: `g v - v ∈ H` for all `v`. -/
theorem IsHyperplane.sub_mem_of_pow_eq_one {H : Submodule (ZMod r) V} (hH : IsHyperplane H)
    (g : Module.End (ZMod r) V) {n : ℕ} (hg : g ^ (r ^ n) = 1) (hgH : ∀ v ∈ H, g v ∈ H)
    (v : V) : g v - v ∈ H := by
  obtain ⟨f, hf, rfl⟩ := hH
  obtain ⟨c, hc⟩ := dual_exists_eq_smul_of_ker_le hf (g := f ∘ₗ g) (fun w hw => hgH w hw)
  have hk : ∀ k : ℕ, f ∘ₗ (g ^ k) = c ^ k • f := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_eq_id, LinearMap.comp_id]
    | succ k ih =>
      rw [pow_succ g k, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.smul_comp,
        hc, smul_smul, pow_succ c k]
  have h1 := hk (r ^ n)
  rw [hg, ZMod.pow_card_pow, Module.End.one_eq_id, LinearMap.comp_id] at h1
  obtain ⟨w, hw⟩ := dual_exists_apply_ne_zero hf
  have h2 := LinearMap.congr_fun h1 w
  rw [LinearMap.smul_apply, smul_eq_mul] at h2
  have hc1 : c = 1 := (mul_right_cancel₀ hw (h2.symm.trans (one_mul _).symm))
  rw [hc1, one_smul] at hc
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ← LinearMap.comp_apply, hc]

/-- **Lemma 4.2(c)**, group-ring form: let `x ∈ G` act on `ι(V)` by conjugation through a linear
automorphism `φ` with `φ ^ (r ^ n) = 1` (e.g. `x` of `r`-power order). If `x⁻¹ η_H x = η_H`,
then `[ι(V), x] ≤ ι(H)`, i.e. `φ v - v ∈ H` for all `v`. -/
theorem sub_mem_of_conj_etaMap_eq {G : Type} [Group G] [Finite G] [Finite V]
    {ι : Multiplicative V →* G} (hι : Function.Injective ι) (x : G) (φ : V ≃ₗ[ZMod r] V)
    (hφ : ∀ v, x⁻¹ * ι (Multiplicative.ofAdd v) * x = ι (Multiplicative.ofAdd (φ v)))
    {n : ℕ} (hφn : (φ : Module.End (ZMod r) V) ^ (r ^ n) = 1)
    {H : Submodule (ZMod r) V} (hH : IsHyperplane H)
    (h : MonoidAlgebra.of ℚ G x⁻¹ * etaMap ι H * MonoidAlgebra.of ℚ G x = etaMap ι H) (v : V) :
    φ v - v ∈ H := by
  have hmap := map_eq_of_conj_etaMap_eq hι x φ hφ hH h
  refine hH.sub_mem_of_pow_eq_one (φ : Module.End (ZMod r) V) hφn (fun w hw => ?_) v
  rw [← hmap]
  exact Submodule.mem_map_of_mem hw

end Stabilizer

section Scalars

variable {r : ℕ} [Fact r.Prime] {K : Type*} [Field K] [Algebra (ZMod r) K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (ZMod r) V]
  [IsScalarTower (ZMod r) K V]

/-- **Companion**: let `V` be a `K`-vector space, viewed as a `ℤ/r`-vector space by restriction
of scalars, and `H` a `ℤ/r`-hyperplane of `V`. If `c ∈ K` maps `H` into itself, then `c` lies in
the prime field `ℤ/r` of `K`. -/
theorem IsHyperplane.mem_range_algebraMap_of_smul_mem {H : Submodule (ZMod r) V}
    (hH : IsHyperplane H) {c : K} (hc : ∀ v ∈ H, c • v ∈ H) :
    c ∈ Set.range (algebraMap (ZMod r) K) := by
  obtain ⟨f, hf, rfl⟩ := hH
  obtain ⟨w, hw⟩ := dual_exists_apply_ne_zero hf
  set w' := (f w)⁻¹ • w with hw'_def
  have hw' : f w' = 1 := by
    rw [hw'_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  set a := f (c • w')
  -- `c` acts on `V / H` as `a`
  have hfc : ∀ u, f (c • u) = f u * a := by
    intro u
    have hu : u - f u • w' ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hw', smul_eq_mul, mul_one, sub_self]
    have h1 : c • u = c • (u - f u • w') + f u • (c • w') := by
      rw [smul_sub, smul_comm c (f u) w', sub_add_cancel]
    rw [h1, map_add, LinearMap.mem_ker.1 (hc _ hu), map_smul, smul_eq_mul, zero_add]
  refine ⟨a, ?_⟩
  by_contra hne
  have hd : c - algebraMap (ZMod r) K a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hker : ∀ u, f ((c - algebraMap (ZMod r) K a) • u) = 0 := by
    intro u
    rw [sub_smul, algebraMap_smul, map_sub, hfc, map_smul, smul_eq_mul, mul_comm, sub_self]
  refine hf (LinearMap.ext fun v => ?_)
  have h := hker ((c - algebraMap (ZMod r) K a)⁻¹ • v)
  rw [smul_smul, mul_inv_cancel₀ hd, one_smul] at h
  simpa using h

/-- **Companion**, second form: `c ^ r = c`. -/
theorem IsHyperplane.pow_eq_self_of_smul_mem {H : Submodule (ZMod r) V}
    (hH : IsHyperplane H) {c : K} (hc : ∀ v ∈ H, c • v ∈ H) : c ^ r = c := by
  obtain ⟨a, rfl⟩ := hH.mem_range_algebraMap_of_smul_mem hc
  rw [← map_pow, ZMod.pow_card]

end Scalars

end OddIso

end
