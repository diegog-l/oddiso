module

public import OddIso.GroupP3

@[expose] public section

/-!
# Prop. 8.2, Step 3: `P` has no direct factor inside `N`

`noFactorInN`: if `ρ₁, ρ₂ : P → P` are the projections of a decomposition `P = B' × B`
(`ρ₁ x ρ₂ x = x`, `ρ₁(P)` and `ρ₂(P)` commute, `ρ₂` idempotent) with `B = ρ₂(P) ≤ N`, then
`B = 1`. This is the form of Step 3 used in `Indecomp.lean` (`NoFactorInN`).

Route (uniform in `p`; it contains the part of Prop. 3.2(f) that is needed):
* `⟨t^p⟩` acts on `Ã` by `(α, β, γ) ↦ ((1 + eT³)α, β, γ)` (`actEnd_of_mem_CN`), so the
  commutator of two elements `(δ, c), (δ', c')` of `N` is `((c - 1)δ' - (c' - 1)δ)`, with
  `u`-component `e T³ δ'_u - e' T³ δ_u` (`comm_eq`, `actEnd_CN_sub`);
* for `b ∈ B`, `[b, t] = [b, ρ₂ t]` (`comm_split`: `b` commutes with `ρ₁(P)`), and
  `[b, t] = δ - tδ` has `u`-component `-Tδ_u`. Hence `Tδ_u ∈ T³R₅` and `T³δ_u = 0`
  (`T3_mul_eq_zero`), so `⟨t^p⟩ ∩ B` acts trivially on `B` and `B` is abelian (`commute_B`);
* so `B ≤ Z(P)` (`mem_center`). For `b = (δ, c) ∈ B`: `b` commutes with `u`, so `c = 1`
  (`CN_eq_one`: `⟨t^p⟩` acts faithfully on `R₅u`); `b` commutes with `t`, so
  `Tδ = 0` and `b = [η, t]` for some `η ∈ Ã` (`exists_T_mul`);
* finally `b = ρ₂ b = [ρ₂ η, ρ₂ t] = 1`, as `B` is abelian.
-/

noncomputable section

namespace OddIso

open Polynomial
open scoped commutatorElement

namespace GroupPF

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### Commutators in `P` -/

theorem ofA_zero : ofA p 0 = 1 := by
  rw [ofA, ofAdd_zero, map_one]

theorem ofA_injective : Function.Injective (ofA p) := by
  intro a b h
  unfold ofA at h
  exact Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)

/-- The commutator of two elements of `P` (whose `C`-parts commute). -/
theorem comm_eq (x z : P p) : ⁅x, z⁆ = ofA p (Multiplicative.toAdd x.left +
    actEnd p x.right (Multiplicative.toAdd z.left) - Multiplicative.toAdd z.left -
    actEnd p z.right (Multiplicative.toAdd x.left)) := by
  have h1 : ⁅x, z⁆ * (z * x) = x * z := by rw [commutatorElement_def]; group
  refine mul_right_cancel (h1.trans ?_)
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_left, ofA, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, toAdd_mul, actP_apply, toAdd_ofAdd]
    abel
  · simp only [SemidirectProduct.mul_right, ofA, SemidirectProduct.right_inl, one_mul]
    exact mul_comm _ _

omit [Fact (p ≠ 2)] in
/-- `δ - tδ = -Tδ`. -/
theorem sub_tEnd (δ : At p) :
    δ - tEnd p δ = -(T p 5 * δ.1, T p 2 * δ.2.1, T p 3 * δ.2.2) := by
  obtain ⟨α, β, γ⟩ := δ
  rw [tEnd_apply]
  simp only [Prod.mk_sub_mk, Prod.neg_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- `c ∈ ⟨t^p⟩` acts as `1 + eT³` on `R₅u` and trivially on `R₂y ⊕ R₃w`. -/
theorem actEnd_CN_sub {c : C p} (hc : c ∈ CN p) :
    ∃ e : R p 5, ∀ δ : At p, actEnd p c δ - δ = (e * (T p 5 ^ 3 * δ.1), 0, 0) := by
  obtain ⟨e, he⟩ := actEnd_of_mem_CN p hc
  refine ⟨e, fun δ => ?_⟩
  obtain ⟨α, β, γ⟩ := δ
  rw [he]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (1 + e * T p 5 ^ 3) * α - α = e * (T p 5 ^ 3 * α)
    ring
  · change β - β = 0
    exact sub_self β
  · change γ - γ = 0
    exact sub_self γ

theorem actEnd_CN_eq {c : C p} (hc : c ∈ CN p) {δ : At p} (h : T p 5 ^ 3 * δ.1 = 0) :
    actEnd p c δ = δ := by
  obtain ⟨e, he⟩ := actEnd_CN_sub p hc
  have h1 := he δ
  rw [h, mul_zero] at h1
  exact sub_eq_zero.mp h1

omit [GammaP p] [Fact (p ≠ 2)] in
/-- In `R_k` (`k ≥ 2`), `T r = 0` implies `r ∈ T R_k`. -/
theorem exists_T_mul {k : ℕ} (hk : 2 ≤ k) (r : R p k) (h : T p k * r = 0) :
    ∃ s : R p k, r = T p k * s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 + 1 := ⟨k - 2, by omega⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [T, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    pow_succ' (X : (ZMod p)[X]) (k' + 1)] at h
  obtain ⟨f, rfl⟩ := (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp h
  refine ⟨Ideal.Quotient.mk _ (X ^ k' * f), ?_⟩
  rw [T, ← map_mul]
  congr 1
  ring

/-- `⟨t^p⟩` acts faithfully on `R₅u`. -/
theorem CN_eq_one {c : C p} (hc : c ∈ CN p) (h : actPoly p c • (1 : R p 5) = 1) : c = 1 := by
  obtain ⟨j, hj⟩ := dvd_val_of_redTau_eq_zero p hc.2.2
  have hlt : p * j < p ^ tauP p := by rw [← hj]; exact ZMod.val_lt _
  have hj0 : j = 0 := by
    by_cases h3 : p = 3
    · subst h3
      have hτ : tauP 3 = 2 := by simp [tauP]
      rw [hτ] at hlt
      have hj3 : j < 3 := by omega
      rw [actPoly, hc.2.1, hj, ZMod.val_zero, pow_zero, one_mul] at h
      have h2 : Ideal.Quotient.mk (Ideal.span {(X : (ZMod 3)[X]) ^ 5})
          ((1 + X) ^ (3 * j) - 1) = 0 := by
        rw [map_sub, map_one, ← mul_one ((1 + X : (ZMod 3)[X]) ^ (3 * j))]
        exact sub_eq_zero.mpr h
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
      have h4 := h2 3 (by norm_num)
      rw [coeff_sub, coeff_one_add_X_pow, coeff_one, ite_eq_right (by norm_num), sub_zero,
        ZMod.natCast_eq_zero_iff] at h4
      interval_cases j <;> revert h4 <;> decide
    · have hτ : tauP p = 1 := by simp [tauP, h3]
      rw [hτ, pow_one] at hlt
      rcases j with _ | j
      · rfl
      · exfalso
        rw [mul_add_one] at hlt
        exact absurd hlt (not_lt.mpr (Nat.le_add_left p (p * j)))
  apply Multiplicative.toAdd.injective
  refine Prod.ext hc.1 (Prod.ext hc.2.1 ?_)
  change (Multiplicative.toAdd c).2.2 = 0
  rw [← ZMod.val_eq_zero, hj, hj0, mul_zero]

/-! ### The direct factor `B = ρ₂(P)` -/

section Split

variable {p} (ρ₁ ρ₂ : P p →* P p) (hmul : ∀ x, ρ₁ x * ρ₂ x = x)
  (hcomm : ∀ x y, Commute (ρ₁ x) (ρ₂ y)) (hN : ∀ x, ρ₂ x ∈ N p)

include hmul hcomm in
/-- `[b, g] = [b, ρ₂ g]` for `b ∈ B`. -/
theorem comm_split (x g : P p) : ⁅ρ₂ x, g⁆ = ⁅ρ₂ x, ρ₂ g⁆ := by
  have hb : ρ₁ g * ρ₂ x = ρ₂ x * ρ₁ g := (hcomm g x).eq
  have hk : ρ₁ g * ⁅ρ₂ x, ρ₂ g⁆ = ⁅ρ₂ x, ρ₂ g⁆ * ρ₁ g := by
    have h := hcomm g ⁅x, g⁆
    rw [map_commutatorElement] at h
    exact h.eq
  calc ⁅ρ₂ x, g⁆ = ⁅ρ₂ x, ρ₁ g * ρ₂ g⁆ := by rw [hmul g]
    _ = ρ₁ g * ⁅ρ₂ x, ρ₂ g⁆ * (ρ₁ g)⁻¹ := by
      rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, ← mul_assoc (ρ₂ x), ← hb]
      simp only [mul_assoc]
    _ = ⁅ρ₂ x, ρ₂ g⁆ := by rw [hk, mul_inv_cancel_right]

include hmul hcomm hN in
/-- For `b = (δ, c) ∈ B`, `T³ δ_u = 0`. -/
theorem T3_mul_eq_zero (x : P p) : T p 5 ^ 3 * (Multiplicative.toAdd (ρ₂ x).left).1 = 0 := by
  obtain ⟨e, he⟩ := actEnd_CN_sub p ((mem_N p).1 (hN x)).2
  obtain ⟨e', he'⟩ := actEnd_CN_sub p ((mem_N p).1 (hN (t p))).2
  have E := comm_split ρ₁ ρ₂ hmul hcomm x (t p)
  rw [comm_eq, comm_eq] at E
  have E' := ofA_injective p E
  have ht0 : Multiplicative.toAdd (t p).left = 0 := rfl
  rw [ht0, map_zero, actEnd_t, add_zero, sub_zero] at E'
  set δ := Multiplicative.toAdd (ρ₂ x).left
  set δ' := Multiplicative.toAdd (ρ₂ (t p)).left
  have E2 : δ - tEnd p δ = (actEnd p (ρ₂ x).right δ' - δ') -
      (actEnd p (ρ₂ (t p)).right δ - δ) := by
    rw [E']; abel
  rw [he, he', sub_tEnd] at E2
  have E3 := congrArg Prod.fst E2
  simp only [Prod.fst_neg, Prod.fst_sub] at E3
  have h5 : T p 5 ^ 5 = 0 := T_pow_eq_zero p le_rfl
  linear_combination (-(T p 5 ^ 2)) * E3 - (e * δ'.1 - e' * δ.1) * h5

include hmul hcomm hN in
/-- `B` is abelian. -/
theorem commute_B (x x' : P p) : ρ₂ x * ρ₂ x' = ρ₂ x' * ρ₂ x := by
  rw [← commutatorElement_eq_one_iff_mul_comm, comm_eq,
    actEnd_CN_eq p ((mem_N p).1 (hN x)).2 (T3_mul_eq_zero ρ₁ ρ₂ hmul hcomm hN x'),
    actEnd_CN_eq p ((mem_N p).1 (hN x')).2 (T3_mul_eq_zero ρ₁ ρ₂ hmul hcomm hN x),
    add_sub_cancel_right, sub_self]
  exact ofA_zero p

include hmul hcomm hN in
/-- `B ≤ Z(P)`. -/
theorem mem_center (x : P p) : ρ₂ x ∈ Subgroup.center (P p) := by
  rw [Subgroup.mem_center_iff]
  intro g
  have h := (hcomm g x).mul_left (commute_B ρ₁ ρ₂ hmul hcomm hN g x)
  rw [hmul] at h
  exact h.eq

end Split

end GroupPF

/-- **Prop. 8.2, Step 3**: a direct factor `B = ρ₂(P)` of `P` contained in `N` is trivial. -/
theorem noFactorInN {p : ℕ} [Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] (ρ₁ ρ₂ : P p →* P p)
    (hmul : ∀ x, ρ₁ x * ρ₂ x = x) (hcomm : ∀ x y, Commute (ρ₁ x) (ρ₂ y))
    (hidem : ∀ x, ρ₂ (ρ₂ x) = ρ₂ x) (hN : ∀ x, ρ₂ x ∈ N p) (x : P p) : ρ₂ x = 1 := by
  have hcen := GroupPF.mem_center ρ₁ ρ₂ hmul hcomm hN x
  rw [Subgroup.mem_center_iff] at hcen
  have hxN := (mem_N p).1 (hN x)
  -- the `C`-part of `ρ₂ x` is trivial
  have hc1 : (ρ₂ x).right = 1 := by
    apply GroupPF.CN_eq_one p hxN.2
    have h1 : ofA p (1, 0, 0) * ρ₂ x = ofA p (actEnd p (ρ₂ x).right (1, 0, 0)) * ρ₂ x :=
      (hcen _).trans (mul_ofA p _ _)
    have h2 := GroupPF.ofA_injective p (mul_right_cancel h1)
    rw [actEnd_u] at h2
    exact (congrArg Prod.fst h2).symm
  obtain ⟨δ, hδ⟩ : ∃ δ, Multiplicative.toAdd (ρ₂ x).left = δ := ⟨_, rfl⟩
  have hb : ρ₂ x = ofA p δ := SemidirectProduct.ext (by rw [← hδ]; rfl) hc1
  have e3 : δ.2.2 = 0 := by
    have h : (Multiplicative.toAdd (ρ₂ x).left).2.2 = 0 := hxN.1
    rwa [hδ] at h
  -- `ρ₂ x` commutes with `t`, so `Tδ = 0`
  have ht : t p * ofA p δ = ofA p δ * t p := by rw [← hb]; exact hcen (t p)
  have ht2 : ⁅ofA p δ, t p⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr ht.symm
  rw [comm_ofA, actEnd_t, GroupPF.sub_tEnd] at ht2
  have ht3 := neg_eq_zero.mp (GroupPF.ofA_injective p (ht2.trans (GroupPF.ofA_zero p).symm))
  obtain ⟨s₁, hs₁⟩ := GroupPF.exists_T_mul p (by norm_num) δ.1 (congrArg Prod.fst ht3)
  obtain ⟨s₂, hs₂⟩ := GroupPF.exists_T_mul p (by norm_num) δ.2.1
    (congrArg (fun z : At p => z.2.1) ht3)
  -- so `ρ₂ x` is a commutator
  have hcomm' : ofA p δ = ⁅ofA p (-s₁, -s₂, 0), t p⁆ := by
    rw [comm_ofA, actEnd_t, GroupPF.sub_tEnd]
    refine congrArg (ofA p) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change δ.1 = -(T p 5 * -s₁)
      rw [hs₁]; ring
    · change δ.2.1 = -(T p 2 * -s₂)
      rw [hs₂]; ring
    · simp [e3]
  calc ρ₂ x = ρ₂ (ρ₂ x) := (hidem x).symm
    _ = ρ₂ ⁅ofA p (-s₁, -s₂, 0), t p⁆ := by rw [hb, hcomm']
    _ = ⁅ρ₂ (ofA p (-s₁, -s₂, 0)), ρ₂ (t p)⁆ := map_commutatorElement _ _ _
    _ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (GroupPF.commute_B ρ₁ ρ₂ hmul hcomm hN _ _)

end OddIso
