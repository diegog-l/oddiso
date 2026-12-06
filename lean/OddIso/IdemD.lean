module

public import Mathlib
public import OddIso.Eps
public import OddIso.Hyper
public import OddIso.Grading
public import OddIso.GroupP2
public import OddIso.XY
public import OddIso.Kappa
public import OddIso.DData

@[expose] public section

/-!
# Lemma 4.6 (`lem:D`): the idempotents `D_i`

Construction of `XY.dData : XY.DData p act` (for every `Q` and every action `act`), following
Subsection 4.3 of the paper.

* `M₁ = R₅u` and `M₂ = R₅u ⊕ R₃w` are `C`-stable `𝔽_p`-subspaces of `Ã` (`IdemD.M₁`,
  `IdemD.M₂`), embedded in `X` by `δ ↦ ofA δ` (`IdemD.iota`, injective). For `x ∈ P`,
  conjugation `δ ↦ x δ x⁻¹` acts on them through the linear maps `IdemD.psi x`; in particular
  `x⁻¹ ι(δ) x = ι(ψ_{x⁻¹} δ)` (`IdemD.conj_iota`) and `ψ_x ^ (p ^ γ) = 1`.
* `𝓗₁` = hyperplanes `H` of `M₁` with `z₀ ∉ H` (`IdemD.Pr₁`), `𝓗₂` = hyperplanes of `M₂` with
  `z₀ ∈ H`, `v ∉ H` (`IdemD.Pr₂`). `P` permutes them (`IdemD.hPr₁`, `IdemD.hPr₂`, using that
  `x` fixes `z₀` and moves `v` within `v⟨z₀⟩`).
* Stabilizers lie in `S` (`IdemD.hst₁`, `IdemD.hst₂`): by Lemma 4.2(c)
  (`IsHyperplane.sub_mem_of_pow_eq_one`) a stabilizer `x` satisfies `[M_r, x] ≤ H`, and by
  Prop. 3.2(d) (`zA_vA_mem_imC_sub`) this forces `φ(x) = 0`.
* Lemma 4.2(a) (`exists_orbit_grading_inv`) gives `ℓ_r` with `ℓ_r(x⁻¹ H x) = ℓ_r(H) + φ(x)`
  (`IdemD.exists_grading`).
* `D_i = Σ_{𝓗₁, ℓ₁ = i} η_H + ε_Q Σ_{𝓗₂, ℓ₂ = i} η_H` (`IdemD.Dfun`), with
  `Σ_{𝓗₁} η_H = 1 - ε_{Z₀}` (`IdemD.sum_Eone`) and
  `Σ_{𝓗₂} η_H = ε_{Z₀} - ε_{Z₀} ε_{⟨v⟩}` (`IdemD.sum_Etwo`), from Lemma 4.2(b)
  (`epsMap_sub_eq_sum`).
-/

noncomputable section

namespace OddIso

namespace XY

open Polynomial

namespace IdemD

/-! ### Generic facts -/

/-- `ε_L` commutes with `y` if every element of `L` does. -/
theorem epsIdem_comm_of {G : Type} [Group G] [Finite G] (L : Subgroup G) (y : G)
    (h : ∀ g ∈ L, g * y = y * g) :
    epsIdem L * MonoidAlgebra.of ℚ G y = MonoidAlgebra.of ℚ G y * epsIdem L := by
  let _ := Fintype.ofFinite L
  unfold epsIdem
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← map_mul, ← map_mul, h g g.2]

/-- The subgroup of `Multiplicative V` of a line `𝔽_r δ` is `⟨δ⟩`. -/
theorem mulSub_span_singleton {r : ℕ} [Fact r.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod r) V] (δ : V) :
    mulSub (Submodule.span (ZMod r) {δ}) = Subgroup.zpowers (Multiplicative.ofAdd δ) := by
  ext x
  rw [mem_mulSub, Submodule.mem_span_singleton, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(a.val : ℤ), ?_⟩
    rw [zpow_natCast, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val,
      ha, ofAdd_toAdd]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ZMod r), by rw [Int.cast_smul_eq_zsmul (ZMod r), toAdd_zpow, toAdd_ofAdd]⟩

theorem mulSub_sup {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (A B : Submodule F V) :
    mulSub (A ⊔ B) = mulSub A ⊔ mulSub B := by
  unfold mulSub
  rw [Submodule.sup_toAddSubgroup]
  exact map_sup AddSubgroup.toSubgroup _ _

/-- Orthogonality bookkeeping for `D_i = A_i + q B_i`. -/
theorem mul_aux {R ι : Type*} [Ring R] [DecidableEq ι] {e q : R} {A B : ι → R}
    (hq : q * q = q) (hqc : ∀ a, q * a = a * q) (hec : ∀ a, e * a = a * e)
    (hA : ∀ i j, A i * A j = if i = j then A i else 0)
    (hB : ∀ i j, B i * B j = if i = j then B i else 0)
    (hAe : ∀ i, A i * e = 0) (hBe : ∀ i, B i * e = B i) (i j : ι) :
    (A i + q * B i) * (A j + q * B j) = if i = j then A i + q * B i else 0 := by
  have hAB : A i * B j = 0 := by rw [← hBe j, ← hec, ← mul_assoc, hAe, zero_mul]
  have hBA : B i * A j = 0 := by rw [← hBe i, mul_assoc, hec, hAe, mul_zero]
  have e1 : A i * (q * B j) = 0 := by rw [← mul_assoc, ← hqc, mul_assoc, hAB, mul_zero]
  have e2 : q * B i * A j = 0 := by rw [mul_assoc, hBA, mul_zero]
  have e3 : q * B i * (q * B j) = q * (B i * B j) := by
    rw [← mul_assoc, mul_assoc q (B i) q, ← hqc (B i), ← mul_assoc, hq, mul_assoc]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, hA, hB, add_zero, zero_add]
  split_ifs <;> simp

end IdemD

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

namespace IdemD

instance finite_At : Finite (At p) :=
  Nat.finite_of_card_ne_zero (by rw [card_At]; exact pow_ne_zero _ hp.out.ne_zero)

/-! ### The subspaces `M₁ = R₅u` and `M₂ = R₅u ⊕ R₃w` of `Ã` -/

/-- Endomorphisms of `Ã` preserving `y`-component `0`. -/
def presY : Submonoid (Module.End (ZMod p)[X] (At p)) where
  carrier := {f | ∀ x : At p, x.2.1 = 0 → (f x).2.1 = 0}
  one_mem' := fun _ h => h
  mul_mem' := fun {_ g} hf hg x hx => hf (g x) (hg x hx)

theorem actEnd_mem_presY (c : C p) : actEnd p c ∈ presY p := by
  apply actEnd_mem
  · rintro ⟨α, β, γ⟩ hβ
    rw [aEnd_apply]
    exact hβ
  · rintro ⟨α, β, γ⟩ hβ
    rw [sEnd_apply]
    exact hβ
  · rintro ⟨α, β, γ⟩ hβ
    change β = 0 at hβ
    subst hβ
    simp [tEnd_apply]

/-- `C` fixes `z₀`. -/
theorem actEnd_zA_eq (c : C p) : actEnd p c (zA p) = zA p :=
  (v_moveBy p c).1 (zA p) (AddSubgroup.mem_zmultiples _)

/-- `M₁ = R₅u`. -/
def M₁ : Submodule (ZMod p) (At p) where
  carrier := {δ | δ.2.1 = 0 ∧ δ.2.2 = 0}
  add_mem' := fun ha hb => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c a ha => by simp_all

/-- `M₂ = R₅u ⊕ R₃w`. -/
def M₂ : Submodule (ZMod p) (At p) where
  carrier := {δ | δ.2.1 = 0}
  add_mem' := fun ha hb => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c a ha => by simp_all

omit [GammaP p] [Fact (p ≠ 2)] in
theorem mem_M₁_iff {δ : At p} : δ ∈ M₁ p ↔ δ.2.1 = 0 ∧ δ.2.2 = 0 := Iff.rfl

omit [GammaP p] [Fact (p ≠ 2)] in
theorem mem_M₂_iff {δ : At p} : δ ∈ M₂ p ↔ δ.2.1 = 0 := Iff.rfl

theorem stable₁ (c : C p) : ∀ δ ∈ M₁ p, actEnd p c δ ∈ M₁ p := by
  rintro ⟨α, β, γ⟩ hδ
  obtain ⟨hβ, hγ⟩ := (mem_M₁_iff p).mp hδ
  change β = 0 at hβ
  change γ = 0 at hγ
  subst hβ hγ
  rw [actEnd_u]
  exact (mem_M₁_iff p).mpr ⟨rfl, rfl⟩

theorem stable₂ (c : C p) : ∀ δ ∈ M₂ p, actEnd p c δ ∈ M₂ p :=
  fun δ h => actEnd_mem_presY p c δ h

/-- `M₁ ≤ N`. -/
theorem ofA_mem_N_of_M₁ (δ : M₁ p) : ofA p (δ : At p) ∈ N p := by
  rw [mem_N]
  refine ⟨?_, one_mem _⟩
  change Multiplicative.ofAdd ((δ : At p).2.2) = 1
  rw [((mem_M₁_iff p).mp δ.2).2, ofAdd_zero]

/-! ### Generic part: a `C`-stable subspace `M ≤ Ã` -/

section Generic

variable (M : Submodule (ZMod p) (At p)) (hM : ∀ c : C p, ∀ δ ∈ M, actEnd p c δ ∈ M)

/-- `ψ_x : δ ↦ x δ x⁻¹` on `M` (Lean's `x * ofA δ * x⁻¹ = ofA (actEnd x.right δ)`). -/
def psi : P p →* Module.End (ZMod p) M where
  toFun x := AddMonoidHom.toZModLinearMap p
    { toFun := fun δ => ⟨actEnd p x.right δ, hM _ _ δ.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun δ => Subtype.ext (by
    change actEnd p (1 : P p).right (δ : At p) = (δ : At p)
    rw [SemidirectProduct.one_right, map_one, one_apply_eq_self])
  map_mul' x y := LinearMap.ext fun δ => Subtype.ext (by
    change actEnd p (x * y).right (δ : At p) = actEnd p x.right (actEnd p y.right (δ : At p))
    rw [SemidirectProduct.mul_right, map_mul, mul_apply_eq_comp])

theorem coe_psi (x : P p) (δ : M) : ((psi p M hM x δ : M) : At p) = actEnd p x.right δ := rfl

theorem psi_pow (x : P p) : psi p M hM x ^ (p ^ gammaP p) = 1 := by
  rw [← map_pow, pow_gammaP_eq_one, map_one]

theorem psi_inv_psi (x : P p) (δ : M) : psi p M hM x⁻¹ (psi p M hM x δ) = δ := by
  show (psi p M hM x⁻¹ * psi p M hM x) δ = δ
  rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem psi_psi_inv (x : P p) (δ : M) : psi p M hM x (psi p M hM x⁻¹ δ) = δ := by
  show (psi p M hM x * psi p M hM x⁻¹) δ = δ
  rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- `ψ_x` as a linear automorphism. -/
def psiE (x : P p) : M ≃ₗ[ZMod p] M :=
  LinearEquiv.ofLinearMap (psi p M hM x) (psi p M hM x⁻¹)
    (LinearMap.ext fun δ => psi_psi_inv p M hM x δ)
    (LinearMap.ext fun δ => psi_inv_psi p M hM x δ)

theorem isHyperplane_map_psi (x : P p) {H : Submodule (ZMod p) M} (hH : IsHyperplane H) :
    IsHyperplane (H.map (psi p M hM x)) :=
  hH.map_linearEquiv (psiE p M hM x)

theorem mem_map_psi (x : P p) (H : Submodule (ZMod p) M) (δ : M) :
    δ ∈ H.map (psi p M hM x) ↔ psi p M hM x⁻¹ δ ∈ H := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [psi_inv_psi]
  · intro h
    exact Submodule.mem_map.mpr ⟨_, h, psi_psi_inv p M hM x δ⟩

theorem map_map_psi (x y : P p) (H : Submodule (ZMod p) M) :
    (H.map (psi p M hM y)).map (psi p M hM x) = H.map (psi p M hM (x * y)) := by
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

theorem map_psi_one (H : Submodule (ZMod p) M) : H.map (psi p M hM 1) = H := by
  rw [map_one, Module.End.one_eq_id, Submodule.map_id]

/-- **Lemma 4.2(a)** applied to `P` acting on a `P`-stable set of hyperplanes of `M` whose
stabilizers lie in `S` (as `ψ_x - 1` maps `M` into the hyperplane, Lemma 4.2(c)). -/
theorem exists_grading (Pr : Submodule (ZMod p) M → Prop)
    (hPr : ∀ (x : P p) (H : Submodule (ZMod p) M), IsHyperplane H → Pr H →
      Pr (H.map (psi p M hM x)))
    (hst : ∀ (x : P p) (H : Submodule (ZMod p) M), IsHyperplane H → Pr H →
      (∀ δ : M, psi p M hM x δ - δ ∈ H) → x ∈ S p) :
    ∃ ℓ : Submodule (ZMod p) M → ZMod p, ∀ (x : P p) (H : Submodule (ZMod p) M),
      IsHyperplane H → Pr H →
        ℓ (H.map (psi p M hM x⁻¹)) = ℓ H + Multiplicative.toAdd (phiP p x) := by
  classical
  let _ : MulAction (P p) {H : Submodule (ZMod p) M // IsHyperplane H ∧ Pr H} :=
    { smul := fun x ω => ⟨ω.1.map (psi p M hM x),
        isHyperplane_map_psi p M hM x ω.2.1, hPr x ω.1 ω.2.1 ω.2.2⟩
      one_smul := fun ω => Subtype.ext (map_psi_one p M hM ω.1)
      mul_smul := fun x y ω => Subtype.ext (map_map_psi p M hM x y ω.1).symm }
  obtain ⟨ℓ, hℓ⟩ := exists_orbit_grading_inv
    (Ω := {H : Submodule (ZMod p) M // IsHyperplane H ∧ Pr H}) (phiP p) (by
      intro ω x hx
      have h1 : ω.1.map (psi p M hM x) = ω.1 :=
        congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hx)
      refine hst x ω.1 ω.2.1 ω.2.2 fun δ => ?_
      refine ω.2.1.sub_mem_of_pow_eq_one (psi p M hM x) (psi_pow p M hM x) (fun w hw => ?_) δ
      rw [← h1]
      exact Submodule.mem_map_of_mem hw)
  refine ⟨fun H => if h : IsHyperplane H ∧ Pr H then ℓ ⟨H, h⟩ else 0, fun x H hH hP => ?_⟩
  have hx := hℓ x ⟨H, hH, hP⟩
  simp only [dite_eq_left (And.intro hH hP),
    dite_eq_left (And.intro (isHyperplane_map_psi p M hM x⁻¹ hH) (hPr x⁻¹ H hH hP))]
  exact hx

open scoped Classical in
/-- The hyperplanes `H` with `Pr H` and `ℓ H = i`. -/
def Hset (Pr : Submodule (ZMod p) M → Prop) (ℓ : Submodule (ZMod p) M → ZMod p) (i : ZMod p) :
    Finset (Submodule (ZMod p) M) :=
  (hyperplanes (ZMod p) M).filter (fun H => Pr H ∧ ℓ H = i)

omit [Fact (p ≠ 2)] in
theorem mem_Hset {Pr : Submodule (ZMod p) M → Prop} {ℓ : Submodule (ZMod p) M → ZMod p}
    {i : ZMod p} {H : Submodule (ZMod p) M} :
    H ∈ Hset p M Pr ℓ i ↔ IsHyperplane H ∧ Pr H ∧ ℓ H = i := by
  simp only [Hset, Finset.mem_filter, mem_hyperplanes]

variable {Qg : Type} [Group Qg] [Finite Qg] (act : Pbar p →* MulAut Qg)

local notation "ofX" => MonoidAlgebra.of ℚ (XG p act)

/-- `ι : M → X`, `δ ↦ ofA δ`. -/
def iota : Multiplicative M →* XG p act :=
  (inP p act).comp ((SemidirectProduct.inl : Multiplicative (At p) →* P p).comp
    (AddMonoidHom.toMultiplicative M.subtype.toAddMonoidHom))

omit [Finite Qg] in
theorem iota_ofAdd (δ : M) : iota p M act (Multiplicative.ofAdd δ) = inP p act (ofA p δ) := rfl

omit [Finite Qg] in
theorem iota_injective : Function.Injective (iota p M act) := by
  have h1 : Function.Injective (inP p act) := SemidirectProduct.inr_injective
  have h2 : Function.Injective (SemidirectProduct.inl : Multiplicative (At p) →* P p) :=
    SemidirectProduct.inl_injective
  have h3 : Function.Injective
      (AddMonoidHom.toMultiplicative M.subtype.toAddMonoidHom) := by
    intro a b h
    exact Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd h))
  rw [iota, MonoidHom.coe_comp, MonoidHom.coe_comp]
  exact h1.comp (h2.comp h3)

omit [Finite Qg] in
/-- `x⁻¹ ι(δ) x = ι(ψ_{x⁻¹} δ)`. -/
theorem conj_iota (x : P p) (δ : M) :
    (inP p act x)⁻¹ * iota p M act (Multiplicative.ofAdd δ) * inP p act x =
      iota p M act (Multiplicative.ofAdd (psi p M hM x⁻¹ δ)) := by
  rw [iota_ofAdd, iota_ofAdd, coe_psi, ← map_inv, ← map_mul, ← map_mul, mul_ofA,
    inv_mul_cancel_right]

theorem epsMap_span (δ : M) :
    epsMap (iota p M act) (Submodule.span (ZMod p) {δ}) =
      epsIdem (Subgroup.zpowers (iota p M act (Multiplicative.ofAdd δ))) := by
  rw [epsMap, mulSub_span_singleton, MonoidHom.map_zpowers]

/-- `Σ_{H ∈ 𝓗, ℓ(H) = i} η_H`. -/
def Esum (Pr : Submodule (ZMod p) M → Prop) (ℓ : Submodule (ZMod p) M → ZMod p) (i : ZMod p) :
    QXG p act :=
  ∑ H ∈ Hset p M Pr ℓ i, etaMap (iota p M act) H

theorem Esum_mul (Pr : Submodule (ZMod p) M → Prop) (ℓ : Submodule (ZMod p) M → ZMod p)
    (i j : ZMod p) :
    Esum p M act Pr ℓ i * Esum p M act Pr ℓ j = if i = j then Esum p M act Pr ℓ i else 0 := by
  have hι := iota_injective p M act
  unfold Esum
  rw [Finset.sum_mul_sum]
  have key : ∀ H ∈ Hset p M Pr ℓ i,
      ∑ H' ∈ Hset p M Pr ℓ j, etaMap (iota p M act) H * etaMap (iota p M act) H' =
        if ℓ H = j then etaMap (iota p M act) H else 0 := by
    intro H hH
    obtain ⟨hH1, hH2, -⟩ := (mem_Hset p M).mp hH
    split_ifs with hHj
    · rw [Finset.sum_eq_single H
        (fun H' hH' hne => etaMap_mul_of_ne hι hH1 ((mem_Hset p M).mp hH').1 (Ne.symm hne))
        (fun h => absurd ((mem_Hset p M).mpr ⟨hH1, hH2, hHj⟩) h), etaMap_idem]
    · refine Finset.sum_eq_zero fun H' hH' => ?_
      obtain ⟨hH'1, -, hH'3⟩ := (mem_Hset p M).mp hH'
      refine etaMap_mul_of_ne hι hH1 hH'1 fun h => hHj ?_
      rw [h]
      exact hH'3
  rw [Finset.sum_congr rfl key]
  split_ifs with hij
  · subst hij
    exact Finset.sum_congr rfl fun H hH => ite_eq_left ((mem_Hset p M).mp hH).2.2
  · exact Finset.sum_eq_zero fun H hH =>
      ite_eq_right fun h => hij ((((mem_Hset p M).mp hH).2.2).symm.trans h)

theorem Esum_mul_sum (Pr : Submodule (ZMod p) M → Prop) (ℓ : Submodule (ZMod p) M → ZMod p)
    (i : ZMod p) : Esum p M act Pr ℓ i * ∑ k, Esum p M act Pr ℓ k = Esum p M act Pr ℓ i := by
  rw [Finset.mul_sum]
  simp [Esum_mul]

theorem sum_Esum (Pr : Submodule (ZMod p) M → Prop) (ℓ : Submodule (ZMod p) M → ZMod p)
    (T : Finset (Submodule (ZMod p) M)) (hT : ∀ H, H ∈ T ↔ IsHyperplane H ∧ Pr H) :
    ∑ i, Esum p M act Pr ℓ i = ∑ H ∈ T, etaMap (iota p M act) H := by
  classical
  rw [← Finset.sum_fiberwise T ℓ (fun H => etaMap (iota p M act) H)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Esum
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext H
  rw [mem_Hset, Finset.mem_filter, hT, and_assoc]

/-- `x⁻¹ E_i x = E_{i + φ(x)}`. -/
theorem conj_Esum (Pr : Submodule (ZMod p) M → Prop) (ℓ : Submodule (ZMod p) M → ZMod p)
    (hPr : ∀ (x : P p) (H : Submodule (ZMod p) M), IsHyperplane H → Pr H →
      Pr (H.map (psi p M hM x)))
    (hℓ : ∀ (x : P p) (H : Submodule (ZMod p) M), IsHyperplane H → Pr H →
      ℓ (H.map (psi p M hM x⁻¹)) = ℓ H + Multiplicative.toAdd (phiP p x))
    (x : P p) (i : ZMod p) :
    ofX ((inP p act x)⁻¹) * Esum p M act Pr ℓ i * ofX (inP p act x) =
      Esum p M act Pr ℓ (i + Multiplicative.toAdd (phiP p x)) := by
  unfold Esum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun H => H.map (psi p M hM x⁻¹)) (fun H => H.map (psi p M hM x))
    ?_ ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨h1, h2, h3⟩ := (mem_Hset p M).mp hH
    exact (mem_Hset p M).mpr ⟨isHyperplane_map_psi p M hM _ h1, hPr _ _ h1 h2,
      by rw [hℓ x H h1 h2, h3]⟩
  · intro H hH
    obtain ⟨h1, h2, h3⟩ := (mem_Hset p M).mp hH
    refine (mem_Hset p M).mpr ⟨isHyperplane_map_psi p M hM _ h1, hPr _ _ h1 h2, ?_⟩
    have h4 := hℓ x⁻¹ H h1 h2
    rw [inv_inv] at h4
    rw [h4, h3, map_inv, toAdd_inv, add_neg_cancel_right]
  · intro H _
    show (H.map (psi p M hM x⁻¹)).map (psi p M hM x) = H
    rw [map_map_psi, mul_inv_cancel, map_psi_one]
  · intro H _
    show (H.map (psi p M hM x)).map (psi p M hM x⁻¹) = H
    rw [map_map_psi, inv_mul_cancel, map_psi_one]
  · intro H _
    exact conj_etaMap (iota p M act) (inP p act x) (psiE p M hM x⁻¹) (conj_iota p M hM act x) H

/-- If `M ≤ N`, the `E_i` commute with `Q`. -/
theorem Esum_comm (Pr : Submodule (ZMod p) M → Prop) (ℓ : Submodule (ZMod p) M → ZMod p)
    (i : ZMod p) (g : Qg) (hN : ∀ δ : M, ofA p (δ : At p) ∈ N p) :
    Esum p M act Pr ℓ i * ofX (SemidirectProduct.inl g) =
      ofX (SemidirectProduct.inl g) * Esum p M act Pr ℓ i := by
  have hc : ∀ y ∈ (iota p M act).range,
      y * SemidirectProduct.inl g = SemidirectProduct.inl g * y := by
    rintro _ ⟨m, rfl⟩
    apply (MonoidAlgebra.of_injective : Function.Injective (MonoidAlgebra.of ℚ (XG p act)))
    rw [map_mul, map_mul]
    exact inP_comm_inl p act (hN (Multiplicative.toAdd m)) g
  unfold Esum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [etaMap, epsMap, sub_mul, mul_sub, epsIdem_comm_of _ _ hc,
    epsIdem_comm_of ((mulSub H).map (iota p M act)) _
      fun y hy => hc y (Subgroup.map_le_range _ _ hy)]

end Generic

/-! ### `𝓗₁` -/

/-- `z₀ ∈ M₁`. -/
def zM₁ : M₁ p := ⟨zA p, (mem_M₁_iff p).mpr ⟨rfl, rfl⟩⟩

/-- `𝓗₁`: `z₀ ∉ H`. -/
abbrev Pr₁ (H : Submodule (ZMod p) (M₁ p)) : Prop := zM₁ p ∉ H

theorem psi_zM₁ (x : P p) : psi p (M₁ p) (stable₁ p) x (zM₁ p) = zM₁ p :=
  Subtype.ext (actEnd_zA_eq p x.right)

theorem hPr₁ (x : P p) (H : Submodule (ZMod p) (M₁ p)) (_ : IsHyperplane H) (h : Pr₁ p H) :
    Pr₁ p (H.map (psi p (M₁ p) (stable₁ p) x)) := by
  show zM₁ p ∉ _
  rw [mem_map_psi, psi_zM₁]
  exact h

theorem hst₁ (x : P p) (H : Submodule (ZMod p) (M₁ p)) (_ : IsHyperplane H) (h : Pr₁ p H)
    (hsub : ∀ δ, psi p (M₁ p) (stable₁ p) x δ - δ ∈ H) : x ∈ S p := by
  by_contra hx
  obtain ⟨⟨α, hα⟩, -⟩ := zA_vA_mem_imC_sub p x.right hx
  have hw : ((α, 0, 0) : At p) ∈ M₁ p := (mem_M₁_iff p).mpr ⟨rfl, rfl⟩
  apply h
  have e : zM₁ p = -(psi p (M₁ p) (stable₁ p) x ⟨(α, 0, 0), hw⟩ - ⟨(α, 0, 0), hw⟩) := by
    apply Subtype.ext
    change zA p = -(actEnd p x.right (α, 0, 0) - (α, 0, 0))
    rw [neg_sub, hα, LinearMap.sub_apply, one_apply_eq_self]
  rw [e]
  exact neg_mem (hsub _)

/-- `ℓ₁ : 𝓗₁ → 𝔽_p`. -/
def ell₁ : Submodule (ZMod p) (M₁ p) → ZMod p :=
  (exists_grading p (M₁ p) (stable₁ p) (Pr₁ p) (hPr₁ p) (hst₁ p)).choose

theorem ell₁_spec : ∀ (x : P p) (H : Submodule (ZMod p) (M₁ p)), IsHyperplane H → Pr₁ p H →
    ell₁ p (H.map (psi p (M₁ p) (stable₁ p) x⁻¹)) =
      ell₁ p H + Multiplicative.toAdd (phiP p x) :=
  (exists_grading p (M₁ p) (stable₁ p) (Pr₁ p) (hPr₁ p) (hst₁ p)).choose_spec

/-! ### `𝓗₂` -/

/-- `z₀ ∈ M₂`. -/
def zM₂ : M₂ p := ⟨zA p, (mem_M₂_iff p).mpr rfl⟩

/-- `v ∈ M₂`. -/
def vM₂ : M₂ p := ⟨vA p, (mem_M₂_iff p).mpr rfl⟩

/-- `𝓗₂`: `z₀ ∈ H`, `v ∉ H`. -/
abbrev Pr₂ (H : Submodule (ZMod p) (M₂ p)) : Prop := zM₂ p ∈ H ∧ vM₂ p ∉ H

theorem psi_zM₂ (x : P p) : psi p (M₂ p) (stable₂ p) x (zM₂ p) = zM₂ p :=
  Subtype.ext (actEnd_zA_eq p x.right)

theorem psi_vM₂ (x : P p) : psi p (M₂ p) (stable₂ p) x (vM₂ p) =
    vM₂ p + (Multiplicative.toAdd x.right).1.val • zM₂ p :=
  Subtype.ext (actEnd_vA p x.right)

theorem hPr₂ (x : P p) (H : Submodule (ZMod p) (M₂ p)) (_ : IsHyperplane H) (h : Pr₂ p H) :
    Pr₂ p (H.map (psi p (M₂ p) (stable₂ p) x)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [mem_map_psi, psi_zM₂]
    exact h1
  · rw [mem_map_psi, psi_vM₂]
    rwa [add_mem_cancel_right (nsmul_mem h1 _)]

theorem hst₂ (x : P p) (H : Submodule (ZMod p) (M₂ p)) (_ : IsHyperplane H) (h : Pr₂ p H)
    (hsub : ∀ δ, psi p (M₂ p) (stable₂ p) x δ - δ ∈ H) : x ∈ S p := by
  by_contra hx
  obtain ⟨-, ⟨α, γ, hα⟩⟩ := zA_vA_mem_imC_sub p x.right hx
  have hw : ((α, 0, γ) : At p) ∈ M₂ p := (mem_M₂_iff p).mpr rfl
  apply h.2
  have e : vM₂ p = -(psi p (M₂ p) (stable₂ p) x ⟨(α, 0, γ), hw⟩ - ⟨(α, 0, γ), hw⟩) := by
    apply Subtype.ext
    change vA p = -(actEnd p x.right (α, 0, γ) - (α, 0, γ))
    rw [neg_sub, hα, LinearMap.sub_apply, one_apply_eq_self]
  rw [e]
  exact neg_mem (hsub _)

/-- `ℓ₂ : 𝓗₂ → 𝔽_p`. -/
def ell₂ : Submodule (ZMod p) (M₂ p) → ZMod p :=
  (exists_grading p (M₂ p) (stable₂ p) (Pr₂ p) (hPr₂ p) (hst₂ p)).choose

theorem ell₂_spec : ∀ (x : P p) (H : Submodule (ZMod p) (M₂ p)), IsHyperplane H → Pr₂ p H →
    ell₂ p (H.map (psi p (M₂ p) (stable₂ p) x⁻¹)) =
      ell₂ p H + Multiplicative.toAdd (phiP p x) :=
  (exists_grading p (M₂ p) (stable₂ p) (Pr₂ p) (hPr₂ p) (hst₂ p)).choose_spec

theorem Zi_zero : Zi p (some 0) = Subgroup.zpowers (z₀ p) := by simp [Zi]

/-! ### The `D_i` -/

variable {Qg : Type} [Group Qg] [Finite Qg] (act : Pbar p →* MulAut Qg)

local notation "ofX" => MonoidAlgebra.of ℚ (XG p act)

local notation "E₁" => Esum p (M₁ p) act (Pr₁ p) (ell₁ p)

local notation "E₂" => Esum p (M₂ p) act (Pr₂ p) (ell₂ p)

theorem epsZi_zero :
    epsZi p act (some 0) = epsIdem (Subgroup.zpowers (inP p act (z₀ p))) := by
  rw [epsZi, Zi_zero, MonoidHom.map_zpowers]

theorem epsMap_zM₁ :
    epsMap (iota p (M₁ p) act) (Submodule.span (ZMod p) {zM₁ p}) = epsZi p act (some 0) := by
  rw [epsMap_span, epsZi_zero]
  rfl

theorem epsMap_zM₂ :
    epsMap (iota p (M₂ p) act) (Submodule.span (ZMod p) {zM₂ p}) = epsZi p act (some 0) := by
  rw [epsMap_span, epsZi_zero]
  rfl

/-- `ε_{⟨z₀, v⟩} = ε_{Z₀} ε_{⟨v⟩}`. -/
theorem epsMap_zv :
    epsMap (iota p (M₂ p) act)
        (Submodule.span (ZMod p) {zM₂ p} ⊔ Submodule.span (ZMod p) {vM₂ p}) =
      epsZi p act (some 0) * epsV p act := by
  have hc := Zi_le_center_X p act (some 0)
  rw [Zi_zero, MonoidHom.map_zpowers] at hc
  rw [epsMap, mulSub_sup, Subgroup.map_sup, mulSub_span_singleton, mulSub_span_singleton,
    MonoidHom.map_zpowers, MonoidHom.map_zpowers, epsZi_zero, epsV, epsIdem_mul_sup _ _ hc]
  rfl

/-- `Σ_{H ∈ 𝓗₁} η_H = 1 - ε_{Z₀}`. -/
theorem sum_Eone : ∑ i, E₁ i = 1 - epsZi p act (some 0) := by
  have h := epsMap_sub_eq_sum (iota_injective p (M₁ p) act)
    (bot_le : (⊥ : Submodule (ZMod p) (M₁ p)) ≤ Submodule.span (ZMod p) {zM₁ p})
  rw [epsMap_bot, epsMap_zM₁] at h
  rw [h]
  exact sum_Esum p (M₁ p) act _ _ _ fun H => by
    simp [Finset.mem_filter, mem_hyperplanes, Submodule.span_singleton_le_iff_mem, Pr₁]

/-- `Σ_{H ∈ 𝓗₂} η_H = ε_{Z₀} - ε_{⟨z₀, v⟩}`. -/
theorem sum_Etwo : ∑ i, E₂ i = epsZi p act (some 0) - epsZi p act (some 0) * epsV p act := by
  have h := epsMap_sub_eq_sum (iota_injective p (M₂ p) act)
    (le_sup_left : Submodule.span (ZMod p) {zM₂ p} ≤
      Submodule.span (ZMod p) {zM₂ p} ⊔ Submodule.span (ZMod p) {vM₂ p})
  rw [epsMap_zM₂, epsMap_zv] at h
  rw [h]
  exact sum_Esum p (M₂ p) act _ _ _ fun H => by
    simp only [Finset.mem_filter, mem_hyperplanes, sup_le_iff,
      Submodule.span_singleton_le_iff_mem, Pr₂]
    tauto

theorem Eone_mul_eps0 (i : ZMod p) : E₁ i * epsZi p act (some 0) = 0 := by
  have h := Esum_mul_sum p (M₁ p) act (Pr₁ p) (ell₁ p) i
  rw [sum_Eone] at h
  rw [← h, mul_assoc, sub_mul, one_mul, epsZi_idem, sub_self, mul_zero]

theorem Etwo_mul_eps0 (i : ZMod p) : E₂ i * epsZi p act (some 0) = E₂ i := by
  have h := Esum_mul_sum p (M₂ p) act (Pr₂ p) (ell₂ p) i
  rw [sum_Etwo] at h
  have key : (epsZi p act (some 0) - epsZi p act (some 0) * epsV p act) * epsZi p act (some 0) =
      epsZi p act (some 0) - epsZi p act (some 0) * epsV p act := by
    rw [sub_mul, epsZi_idem, mul_assoc, ← epsZi_central p act (some 0) (epsV p act),
      ← mul_assoc, epsZi_idem]
  rw [← h, mul_assoc, key]

theorem epsQX_central (a : QXG p act) : epsQX p act * a = a * epsQX p act :=
  epsIdem_central _ a

theorem epsQX_idem : epsQX p act * epsQX p act = epsQX p act := epsIdem_idem _

omit [Finite Qg] in
theorem inl_mem_N₁ (g : Qg) : (SemidirectProduct.inl g : XG p act) ∈ N₁ p act :=
  MonoidHom.mem_range.mpr ⟨g, rfl⟩

theorem epsQX_mul_inl (g : Qg) : epsQX p act * ofX (SemidirectProduct.inl g) = epsQX p act :=
  epsIdem_mul_of_mem _ (inl_mem_N₁ p act g)

theorem inl_mul_epsQX (g : Qg) : ofX (SemidirectProduct.inl g) * epsQX p act = epsQX p act :=
  of_mul_epsIdem_of_mem _ (inl_mem_N₁ p act g)

/-- `D_i = Σ_{H ∈ 𝓗₁, ℓ₁(H) = i} η_H + ε_Q Σ_{H ∈ 𝓗₂, ℓ₂(H) = i} η_H`. -/
def Dfun (i : ZMod p) : QXG p act := E₁ i + epsQX p act * E₂ i

theorem Dfun_mul (i j : ZMod p) :
    Dfun p act i * Dfun p act j = if i = j then Dfun p act i else 0 := by
  unfold Dfun
  exact mul_aux (A := E₁) (B := E₂) (epsQX_idem p act) (epsQX_central p act)
    (epsZi_central p act (some 0)) (Esum_mul p (M₁ p) act _ _) (Esum_mul p (M₂ p) act _ _)
    (Eone_mul_eps0 p act) (Etwo_mul_eps0 p act) i j

theorem Dfun_comm_Q (i : ZMod p) (g : Qg) :
    Dfun p act i * ofX (SemidirectProduct.inl g) = ofX (SemidirectProduct.inl g) * Dfun p act i := by
  unfold Dfun
  have hL : epsQX p act * E₂ i * ofX (SemidirectProduct.inl g) = E₂ i * epsQX p act := by
    rw [epsQX_central p act (E₂ i), mul_assoc, epsQX_mul_inl]
  have hR : ofX (SemidirectProduct.inl g) * (epsQX p act * E₂ i) = E₂ i * epsQX p act := by
    rw [← mul_assoc, inl_mul_epsQX, epsQX_central]
  rw [add_mul, mul_add, Esum_comm p (M₁ p) act _ _ i g (ofA_mem_N_of_M₁ p), hL, hR]

theorem Dfun_conj (i : ZMod p) (x : P p) :
    ofX ((inP p act x)⁻¹) * Dfun p act i * ofX (inP p act x) =
      Dfun p act (i + Multiplicative.toAdd (phiP p x)) := by
  unfold Dfun
  have hq : ∀ a b c : QXG p act, a * (epsQX p act * b) * c = epsQX p act * (a * b * c) := by
    intro a b c
    rw [← mul_assoc a, ← epsQX_central p act a]
    simp only [mul_assoc]
  rw [mul_add, add_mul, hq,
    conj_Esum p (M₁ p) (stable₁ p) act _ _ (hPr₁ p) (ell₁_spec p),
    conj_Esum p (M₂ p) (stable₂ p) act _ _ (hPr₂ p) (ell₂_spec p)]

theorem Dfun_sum :
    1 - ∑ i, Dfun p act i = epsZi p act (some 0) * (1 - epsQX p act) +
      epsZi p act (some 0) * epsQX p act * epsV p act := by
  have hc : epsQX p act * epsZi p act (some 0) = epsZi p act (some 0) * epsQX p act :=
    (epsZi_central p act (some 0) _).symm
  unfold Dfun
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Eone, sum_Etwo, mul_sub, ← mul_assoc, hc,
    mul_sub, mul_one]
  abel

end IdemD

variable {Qg : Type} [Group Qg] [Finite Qg] (act : Pbar p →* MulAut Qg)

/-- **Lemma 4.6** (`lem:D`): the idempotents `D_i` of `ℚX`, for every `Q` and every action. -/
def dData : DData p act where
  D := IdemD.Dfun p act
  mul_D := IdemD.Dfun_mul p act
  comm_Q := IdemD.Dfun_comm_Q p act
  conj_D := IdemD.Dfun_conj p act
  sum_D := IdemD.Dfun_sum p act

end XY

end OddIso

end
