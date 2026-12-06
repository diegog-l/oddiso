module

public import OddIso.GroupP3

@[expose] public section

/-!
# The subgroup `Z ≅ C_p²` and its `p + 1` subgroups `Z_i` of order `p`

`Z = ⟨z₀, z₁⟩ ≤ Z(P) ∩ N` (Construction 3.1, Prop. 3.2(b)). Here:
* `zElt : 𝔽_p² → P`, `(a, b) ↦ a T⁴u + b Ty`, is an injective homomorphism onto `Z`
  (`mem_Z_iff`, `card_Z`), so `Z ≅ C_p²`;
* `Z_i` is the image of the line `𝔽_p · coZ i` (`mem_Zi_iff`), so `|Z_i| = p`;
* every non-zero vector lies on exactly one line `coZ i` (`lineIdx`, `eq_of_smul_coZ`); this
  is what `sum_lines` uses. (That the `Z_i` are all the subgroups of order `p` of `Z` and meet
  pairwise trivially is not formalized; it is not needed.) `Zi_sup`: any two distinct `Z_i`
  generate `Z`;
* `sum_lines`: `Σ_i Σ_{n ∈ 𝔽_p} f(n · coZ i) = p f(0) + Σ_{c ∈ 𝔽_p²} f(c)`. In `ℚX` this gives
  `Σ_i ε_{Z_i} = 1 + p ε_Z`, used for the idempotents in the definition of `κ` (Subsection 4.1).
-/

noncomputable section

namespace OddIso

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### Lines in `𝔽_p²` -/

section Lines

omit [Fact (p ≠ 2)]

theorem coZ_ne_zero (i : Option (ZMod p)) : coZ p i ≠ 0 := by
  rcases coZ_cases p i with ⟨-, h⟩ | ⟨-, h⟩ | ⟨e, -, -, h⟩ <;> rw [h] <;>
    simp [Prod.ext_iff]

/-- The line through a non-zero `c`. -/
def lineIdx (c : ZMod p × ZMod p) : Option (ZMod p) :=
  if c.2 = 0 then some 0 else if c.1 = 0 then none else some (c.1 / c.2)

/-- The coefficient of `c` on its line. -/
def lineCoef (c : ZMod p × ZMod p) : ZMod p := if c.2 = 0 then c.1 else c.2

theorem eq_lineCoef_smul (c : ZMod p × ZMod p) : c = lineCoef p c • coZ p (lineIdx p c) := by
  obtain ⟨c1, c2⟩ := c
  unfold lineCoef lineIdx
  by_cases h2 : c2 = 0
  · subst h2; simp [coZ]
  · by_cases h1 : c1 = 0
    · subst h1; simp [h2, coZ]
    · have hd : c1 / c2 ≠ 0 := div_ne_zero h1 h2
      simp only [h2, h1, ↓reduceIte, coZ, hd, Prod.smul_mk, smul_eq_mul, mul_one]
      exact Prod.ext (by field_simp) rfl

theorem lineCoef_ne_zero {c : ZMod p × ZMod p} (hc : c ≠ 0) : lineCoef p c ≠ 0 := by
  unfold lineCoef
  split_ifs with h2
  · intro h1; exact hc (Prod.ext h1 h2)
  · exact h2

theorem lineIdx_smul {n : ZMod p} (hn : n ≠ 0) (i : Option (ZMod p)) :
    lineIdx p (n • coZ p i) = i ∧ lineCoef p (n • coZ p i) = n := by
  rcases coZ_cases p i with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨e, he, rfl, h⟩
  · rw [h]; simp [lineIdx, lineCoef, hn]
  · rw [h]; simp [lineIdx, lineCoef]
  · rw [h]; simp [lineIdx, lineCoef, hn, he, mul_div_cancel_left₀ e hn]

/-- Two non-zero points on lines `i`, `j` agree only if `i = j`. -/
theorem eq_of_smul_coZ {n m : ZMod p} {i j : Option (ZMod p)} (hn : n ≠ 0)
    (h : n • coZ p i = m • coZ p j) : i = j := by
  have hm : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact smul_ne_zero hn (coZ_ne_zero p i) h
  rw [← (lineIdx_smul p hn i).1, h, (lineIdx_smul p hm j).1]

/-- For `i ≠ j`, `coZ i`, `coZ j` are linearly independent. -/
theorem smul_add_smul_eq_zero {n m : ZMod p} {i j : Option (ZMod p)} (hij : i ≠ j)
    (h : n • coZ p i + m • coZ p j = 0) : n = 0 ∧ m = 0 := by
  have h' : n • coZ p i = (-m) • coZ p j := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
  by_cases hn : n = 0
  · subst hn
    rw [zero_smul, eq_comm, smul_eq_zero] at h'
    refine ⟨rfl, ?_⟩
    rcases h' with h' | h'
    · exact neg_eq_zero.1 h'
    · exact absurd h' (coZ_ne_zero p j)
  · exact absurd (eq_of_smul_coZ p hn h') hij

/-- For `i ≠ j`, `(n, m) ↦ n coZ i + m coZ j` is onto `𝔽_p²`. -/
theorem exists_smul_add_smul {i j : Option (ZMod p)} (hij : i ≠ j) (c : ZMod p × ZMod p) :
    ∃ n m : ZMod p, c = n • coZ p i + m • coZ p j := by
  let f : ZMod p × ZMod p → ZMod p × ZMod p := fun x => x.1 • coZ p i + x.2 • coZ p j
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : (x.1 - y.1) • coZ p i + (x.2 - y.2) • coZ p j = 0 := by
      simp only [f] at hxy
      rw [sub_smul, sub_smul, sub_add_sub_comm, hxy, sub_self]
    obtain ⟨h1, h2⟩ := smul_add_smul_eq_zero p hij h0
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj c
  exact ⟨x.1, x.2, hx.symm⟩

/-- Non-zero points of `𝔽_p²` ↔ (line, non-zero coefficient). -/
def lineEquiv : Option (ZMod p) × {n : ZMod p // n ≠ 0} ≃ {c : ZMod p × ZMod p // c ≠ 0} where
  toFun x := ⟨x.2.1 • coZ p x.1, smul_ne_zero x.2.2 (coZ_ne_zero p x.1)⟩
  invFun c := (lineIdx p c.1, ⟨lineCoef p c.1, lineCoef_ne_zero p c.2⟩)
  left_inv x := Prod.ext (lineIdx_smul p x.2.2 x.1).1 (Subtype.ext (lineIdx_smul p x.2.2 x.1).2)
  right_inv c := Subtype.ext (eq_lineCoef_smul p c.1).symm

theorem sum_ne_zero_add {A : Type*} [AddCommMonoid A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (g : ι → A) : ∑ x, g x = g a + ∑ x : {x // x ≠ a}, g x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  exact Finset.sum_subtype _ (fun x => by simp) g

/-- `Σ_{i ∈ I} Σ_{n ∈ 𝔽_p} f(n coZ i) = p f(0) + Σ_{c ∈ 𝔽_p²} f(c)`: the `p + 1` lines cover
`𝔽_p² \ 0` exactly once and `0` exactly `p + 1` times. -/
theorem sum_lines {A : Type*} [AddCommMonoid A] (f : ZMod p × ZMod p → A) :
    ∑ i : Option (ZMod p), ∑ n : ZMod p, f (n • coZ p i) = p • f 0 + ∑ c, f c := by
  have h1 : ∀ i : Option (ZMod p), ∑ n : ZMod p, f (n • coZ p i) =
      f 0 + ∑ n : {n : ZMod p // n ≠ 0}, f ((n : ZMod p) • coZ p i) := by
    intro i
    rw [sum_ne_zero_add (A := A) (ι := ZMod p) 0 (fun n : ZMod p => f (n • coZ p i)), zero_smul]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    ZMod.card, sum_ne_zero_add (A := A) (ι := ZMod p × ZMod p) 0 f, succ_nsmul, add_assoc]
  congr 2
  exact (Fintype.sum_prod_type' (fun i (n : {n : ZMod p // n ≠ 0}) =>
    f ((n : ZMod p) • coZ p i))).symm.trans
    (Fintype.sum_equiv (lineEquiv p) _ (fun c : {c : ZMod p × ZMod p // c ≠ 0} => f c)
      fun x => rfl)

end Lines

/-! ### `Z ≅ C_p²` -/

/-- `(a, b) ↦ a T⁴u + b Ty ∈ Ã`. -/
def zAt : ZMod p × ZMod p →+ At p where
  toFun c := (c.1 • T p 5 ^ 4, c.2 • T p 2, 0)
  map_zero' := by simp
  map_add' c c' := by simp only [Prod.fst_add, Prod.snd_add, add_smul, Prod.mk_add_mk, add_zero]

omit [Fact (p ≠ 2)] in
theorem genZ_eq_zAt (i : Option (ZMod p)) : genZ p i = zAt p (coZ p i) := rfl

omit [Fact (p ≠ 2)] in
theorem smul_eq_zero_of_ne {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {x : M} (hx : x ≠ 0)
    {n : ZMod p} (h : n • x = 0) : n = 0 := by
  by_contra hn
  apply hx
  rw [← one_smul (ZMod p) x, ← inv_mul_cancel₀ hn, mul_smul, h, smul_zero]

omit [Fact (p ≠ 2)] in
theorem zAt_injective : Function.Injective (zAt p) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h1 : c.1 • T p 5 ^ 4 = 0 := congrArg Prod.fst hc
  have h2 : c.2 • T p 2 = 0 := congrArg (fun x : At p => x.2.1) hc
  refine Prod.ext (smul_eq_zero_of_ne p (T_pow_ne_zero p (by norm_num)) h1) ?_
  have hT : (T p 2 : R p 2) ≠ 0 := by simpa using T_pow_ne_zero p (k := 2) (n := 1) (by norm_num)
  exact smul_eq_zero_of_ne p hT h2

theorem ofA_injective : Function.Injective (ofA p) := fun x y h => by
  simpa [ofA] using congrArg (fun z : P p => Multiplicative.toAdd z.left) h

theorem ofA_zero : ofA p 0 = 1 := by
  show SemidirectProduct.inl (Multiplicative.ofAdd (0 : At p)) = 1
  rw [ofAdd_zero, map_one]

/-- `(a, b) ↦ z₀^a z₁^b`. -/
def zElt (c : ZMod p × ZMod p) : P p := ofA p (zAt p c)

/-- `zElt` as a homomorphism. -/
def zHom : Multiplicative (ZMod p × ZMod p) →* P p where
  toFun c := zElt p (Multiplicative.toAdd c)
  map_one' := by simp [zElt, ofA_zero]
  map_mul' c c' := by simp only [zElt, toAdd_mul, map_add, ofA_add]

theorem zElt_add (c c' : ZMod p × ZMod p) : zElt p (c + c') = zElt p c * zElt p c' :=
  (zHom p).map_mul (Multiplicative.ofAdd c) (Multiplicative.ofAdd c')

theorem zElt_zero : zElt p 0 = 1 := (zHom p).map_one

theorem zElt_zsmul (k : ℤ) (c : ZMod p × ZMod p) : zElt p (k • c) = zElt p c ^ k :=
  (zHom p).map_zpow (Multiplicative.ofAdd c) k

theorem zElt_nsmul (k : ℕ) (c : ZMod p × ZMod p) : zElt p (k • c) = zElt p c ^ k :=
  (zHom p).map_pow (Multiplicative.ofAdd c) k

theorem zElt_injective : Function.Injective (zElt p) :=
  (ofA_injective p).comp (zAt_injective p)

theorem zHom_injective : Function.Injective (zHom p) := zElt_injective p

theorem z₀_eq : z₀ p = zElt p (1, 0) := by simp [z₀, zElt, zAt]
theorem z₁_eq : z₁ p = zElt p (0, 1) := by simp [z₁, zElt, zAt]

theorem Zi_eq_zElt (i : Option (ZMod p)) : Zi p i = Subgroup.zpowers (zElt p (coZ p i)) :=
  Zi_eq p i

/-- `zElt c ∈ Z_i` iff `c` is on the line `coZ i`. -/
theorem mem_Zi_iff (i : Option (ZMod p)) (c : ZMod p × ZMod p) :
    zElt p c ∈ Zi p i ↔ ∃ n : ZMod p, c = n • coZ p i := by
  rw [Zi_eq_zElt, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [← zElt_zsmul] at hk
    exact ⟨(k : ZMod p), by rw [← zElt_injective p hk, Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨(n.val : ℤ), ?_⟩
    rw [← zElt_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]
    simp

/-- The elements of `Z_i`. -/
theorem mem_Zi_iff' (i : Option (ZMod p)) (x : P p) :
    x ∈ Zi p i ↔ ∃ n : ZMod p, zElt p (n • coZ p i) = x := by
  constructor
  · intro hx
    rw [Zi_eq_zElt, Subgroup.mem_zpowers_iff] at hx
    obtain ⟨k, rfl⟩ := hx
    refine ⟨(k : ZMod p), ?_⟩
    rw [Int.cast_smul_eq_zsmul, zElt_zsmul]
  · rintro ⟨n, rfl⟩
    exact (mem_Zi_iff p i _).2 ⟨n, rfl⟩

/-- `Z` is the image of `zElt`. -/
theorem Z_eq_range : Z p = (zHom p).range := by
  apply le_antisymm
  · rw [Z, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (1, 0), (z₀_eq p).symm⟩
    · exact ⟨Multiplicative.ofAdd (0, 1), (z₁_eq p).symm⟩
  · rintro _ ⟨c, rfl⟩
    have hc : Multiplicative.toAdd c =
        (Multiplicative.toAdd c).1.val • ((1 : ZMod p), (0 : ZMod p)) +
          (Multiplicative.toAdd c).2.val • ((0 : ZMod p), (1 : ZMod p)) := by
      ext <;> simp
    have h0 : z₀ p ∈ Z p := Subgroup.subset_closure (by simp)
    have h1 : z₁ p ∈ Z p := Subgroup.subset_closure (by simp)
    change zElt p (Multiplicative.toAdd c) ∈ Z p
    rw [hc, zElt_add, zElt_nsmul, zElt_nsmul, ← z₀_eq, ← z₁_eq]
    exact mul_mem (pow_mem h0 _) (pow_mem h1 _)

theorem mem_Z_iff (x : P p) : x ∈ Z p ↔ ∃ c, zElt p c = x := by
  rw [Z_eq_range]
  exact ⟨fun ⟨c, hc⟩ => ⟨_, hc⟩, fun ⟨c, hc⟩ => ⟨Multiplicative.ofAdd c, hc⟩⟩

theorem card_Z : Nat.card (Z p) = p ^ 2 := by
  rw [Z_eq_range, ← Nat.card_congr (MonoidHom.ofInjective (zHom_injective p)).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]

theorem Zi_le_Z (i : Option (ZMod p)) : Zi p i ≤ Z p := by
  rw [Zi_eq_zElt, Subgroup.zpowers_le, mem_Z_iff]
  exact ⟨_, rfl⟩

theorem Z_le_center : Z p ≤ Subgroup.center (P p) := (prop_P_b p).1

theorem Z_le_N : Z p ≤ N p := by
  rw [Z, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact Zi_le_N p (some 0) (by simp [Zi, Subgroup.mem_zpowers])
  · exact Zi_le_N p none (Subgroup.mem_zpowers _)

/-- Two distinct `Z_i` generate `Z`. -/
theorem Zi_sup {i j : Option (ZMod p)} (hij : i ≠ j) : Zi p i ⊔ Zi p j = Z p := by
  refine le_antisymm (sup_le (Zi_le_Z p i) (Zi_le_Z p j)) fun x hx => ?_
  obtain ⟨c, rfl⟩ := (mem_Z_iff p x).1 hx
  obtain ⟨n, m, rfl⟩ := exists_smul_add_smul p hij c
  rw [zElt_add]
  exact mul_mem (Subgroup.mem_sup_left ((mem_Zi_iff p i _).2 ⟨n, rfl⟩))
    (Subgroup.mem_sup_right ((mem_Zi_iff p j _).2 ⟨m, rfl⟩))

end OddIso

end
