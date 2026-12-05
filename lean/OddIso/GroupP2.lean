module

public import OddIso.GroupP

@[expose] public section

/-!
# Section 3 of the paper: Proposition 3.2 (b), (c), (d) and the exponent of `P`

Ported from `odd-iso-lean` `OddIso/GroupP.lean` (the case `p = 3`, commit 41b7f6e),
lines 520–986, for an arbitrary odd prime `p`. The `decide`s of the old file are replaced by
uniform arguments:
* `not_X_cube_dvd` is the case `i ≠ 0` of the valuation equation (2) of the paper (`eq:val`), proved from the
  coefficients of `T` and `T²` of `(1 + T²)^j (1 + T)^k`;
* `nsmul_zA_eq_zero_iff` and `redBeta_eq_zero_iff` use `ZMod.natCast_eq_zero_iff`.

New for general `p`: Prop. 3.2(d) for every power `v^n` (the paper's `x ~ x v^ε`,
`ε ∈ 𝔽_p^×`), and the exponent of `P` (`pow_gammaP_eq_one`), which the old file did not need.
-/

noncomputable section

namespace OddIso

open Polynomial
open scoped commutatorElement

/-! ### Elementary facts about `β`, `τ` and `ZMod` -/



theorem val_one_of_one_lt {n : ℕ} (h : 1 < n) : (1 : ZMod n).val = 1 := by
  have : Fact (1 < n) := ⟨h⟩
  exact ZMod.val_one n

theorem nsmul_zmod_eq_zero {n m : ℕ} (h : n ∣ m) (x : ZMod n) : m • x = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m n).mpr h, zero_mul]

/-- `(1 + Y)^j = 1 + jY + Y² r` in a commutative ring. -/
theorem one_add_pow_eq {A : Type*} [CommRing A] (Y : A) (j : ℕ) :
    ∃ r : A, (1 + Y) ^ j = 1 + (j : A) * Y + Y ^ 2 * r := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨n + r + r * Y, by rw [pow_succ, hr]; push_cast; ring⟩

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p]

theorem one_lt_pow_gammaP : 1 < p ^ gammaP p :=
  Nat.one_lt_pow (gammaP_pos p).ne' hp.out.one_lt

theorem one_lt_pow_tauP : 1 < p ^ tauP p :=
  Nat.one_lt_pow (tauP_pos p).ne' hp.out.one_lt

/-! ### Computations in `R_k` and `Ã` -/

theorem mulT_T_pow (k j : ℕ) (h : 5 ≤ k + j) (n : ℕ) :
    mulT p k j h (T p k ^ n) = T p 5 ^ (j + n) := by
  have h1 : mulT p k j h (T p k ^ n) = ((X : (ZMod p)[X]) ^ n) • T p 5 ^ j := by
    rw [T, ← map_pow]; rfl
  rw [h1, T_pow_eq_smul p 5 j, smul_smul, ← pow_add, add_comm n j, ← T_pow_eq_smul]

theorem T_pow_eq_zero {k n : ℕ} (h : k ≤ n) : T p k ^ n = 0 := by
  rw [T_pow_eq_smul]; exact X_pow_smul_R p h 1

theorem T_pow_ne_zero {k n : ℕ} (h : n < k) : T p k ^ n ≠ 0 := by
  rw [T, ← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  intro hd
  simpa using hd n h

theorem X_smul_R (k n : ℕ) (r : R p k) : ((X : (ZMod p)[X]) ^ n) • r = T p k ^ n * r := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [T, ← map_pow, ← map_mul]; rfl

theorem aEnd_apply (α : R p 5) (β : R p 2) (γ : R p 3) : aEnd p (α, β, γ) =
    (α + (-mulT p 2 4 (by norm_num) β + mulT p 3 2 (by norm_num) γ), β, γ) := by
  simp [aEnd, Dmap]

theorem sEnd_apply (α : R p 5) (β : R p 2) (γ : R p 3) : sEnd p (α, β, γ) =
    (α + T p 5 ^ 2 * α, β, γ + T p 3 ^ 2 * γ) := by
  simp [sEnd, add_smul, X_smul_R]

theorem tEnd_apply (α : R p 5) (β : R p 2) (γ : R p 3) : tEnd p (α, β, γ) =
    (α + T p 5 * α, β + T p 2 * β, γ + T p 3 * γ) := by
  have hX : ∀ (k : ℕ) (r : R p k), (X : (ZMod p)[X]) • r = T p k * r := fun k r => by
    simpa using X_smul_R p k 1 r
  simp [tEnd, add_smul, hX]

/-- Endomorphisms which fix `H` pointwise and move `α` by elements of `H`. -/
def moveBy (H : AddSubgroup (At p)) (α : At p) : Submonoid (Module.End (ZMod p)[X] (At p)) where
  carrier := {f | (∀ h ∈ H, f h = h) ∧ f α - α ∈ H}
  one_mem' := ⟨fun _ _ => rfl, by simp⟩
  mul_mem' := fun {f g} hf hg => by
    refine ⟨fun h hh => ?_, ?_⟩
    · change f (g h) = h
      rw [hg.1 h hh, hf.1 h hh]
    · change f (g α) - α ∈ H
      have e : f (g α) - f α = g α - α := by rw [← map_sub]; exact hf.1 _ hg.2
      have : f (g α) - α = (g α - α) + (f α - α) := by rw [← e]; abel
      rw [this]
      exact add_mem hg.2 hf.2

theorem mem_moveBy_zmultiples {f : Module.End (ZMod p)[X] (At p)} {ζ α : At p} (h1 : f ζ = ζ)
    (h2 : f α - α ∈ AddSubgroup.zmultiples ζ) : f ∈ moveBy p (AddSubgroup.zmultiples ζ) α := by
  refine ⟨fun h hh => ?_, h2⟩
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  rw [map_zsmul, h1]

/-- `v`, as an element of `Ã`. -/
def vA : At p := (0, 0, T p 3 ^ 2)
/-- `z₀`, as an element of `Ã`. -/
def zA : At p := (T p 5 ^ 4, 0, 0)
/-- `n m + y + v`, as an element of `Ã`. -/
def tauA (n : ℕ) : At p := (n • T p 5 ^ 3, 1, T p 3 ^ 2)
/-- `n z₀ + z₁`, as an element of `Ã`. -/
def zetaA (n : ℕ) : At p := (n • T p 5 ^ 4, T p 2, 0)

theorem T_mul_pow (k n : ℕ) : T p k * T p k ^ n = T p k ^ (n + 1) := (pow_succ' _ _).symm

theorem mulT_one (k j : ℕ) (h : 5 ≤ k + j) : mulT p k j h 1 = T p 5 ^ j := by
  simpa using mulT_T_pow p k j h 0

theorem mulT_T (k j : ℕ) (h : 5 ≤ k + j) : mulT p k j h (T p k) = T p 5 ^ (j + 1) := by
  simpa using mulT_T_pow p k j h 1

theorem aEnd_zA : aEnd p (zA p) = zA p := by simp [zA, aEnd_apply]
theorem sEnd_zA : sEnd p (zA p) = zA p := by
  rw [zA, sEnd_apply, ← pow_add, T_pow_eq_zero p (k := 5) (n := 2 + 4) (by norm_num)]; simp
theorem tEnd_zA : tEnd p (zA p) = zA p := by
  rw [zA, tEnd_apply, T_mul_pow, T_pow_eq_zero p (k := 5) (n := 4 + 1) (by norm_num)]; simp

theorem aEnd_vA : aEnd p (vA p) = vA p + zA p := by
  rw [vA, zA, aEnd_apply, mulT_T_pow]; simp
theorem sEnd_vA : sEnd p (vA p) = vA p := by
  rw [vA, sEnd_apply, ← pow_add, T_pow_eq_zero p (k := 3) (n := 2 + 2) (by norm_num)]; simp
theorem tEnd_vA : tEnd p (vA p) = vA p := by
  rw [vA, tEnd_apply, T_mul_pow, T_pow_eq_zero p (k := 3) (n := 2 + 1) (by norm_num)]; simp

theorem aEnd_zetaA (n : ℕ) : aEnd p (zetaA p n) = zetaA p n := by
  rw [zetaA, aEnd_apply, mulT_T, T_pow_eq_zero p (k := 5) (n := 4 + 1) (by norm_num)]; simp
theorem sEnd_zetaA (n : ℕ) : sEnd p (zetaA p n) = zetaA p n := by
  rw [zetaA, sEnd_apply, mul_smul_comm, ← pow_add,
    T_pow_eq_zero p (k := 5) (n := 2 + 4) (by norm_num)]; simp
theorem tEnd_zetaA (n : ℕ) : tEnd p (zetaA p n) = zetaA p n := by
  rw [zetaA, tEnd_apply, mul_smul_comm, T_mul_pow,
    T_pow_eq_zero p (k := 5) (n := 4 + 1) (by norm_num), ← pow_two (T p 2),
    T_pow_eq_zero p (k := 2) (n := 2) le_rfl]; simp

theorem aEnd_tauA (n : ℕ) : aEnd p (tauA p n) = tauA p n := by
  rw [tauA, aEnd_apply, mulT_one, mulT_T_pow]; simp
theorem sEnd_tauA (n : ℕ) : sEnd p (tauA p n) = tauA p n := by
  rw [tauA, sEnd_apply, mul_smul_comm, ← pow_add, ← pow_add,
    T_pow_eq_zero p (k := 5) (n := 2 + 3) (by norm_num),
    T_pow_eq_zero p (k := 3) (n := 2 + 2) (by norm_num)]; simp
theorem tEnd_tauA (n : ℕ) : tEnd p (tauA p n) = tauA p n + zetaA p n := by
  rw [tauA, zetaA, tEnd_apply, mul_smul_comm, T_mul_pow, T_mul_pow,
    T_pow_eq_zero p (k := 3) (n := 2 + 1) (by norm_num)]; simp

/-- The reduction `ZMod (p^β) → ZMod p` (the exponent of `a` modulo `p`). -/
def redBeta : ZMod (p ^ gammaP p) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (gammaP_pos p).ne') (ZMod p)

theorem redBeta_eq_zero_iff (i : ZMod (p ^ gammaP p)) : redBeta p i = 0 ↔ p ∣ i.val := by
  rw [redBeta, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- The polynomial by which `c` acts on `R₅u`, and on the `w`-component. -/
def actPoly (c : C p) : (ZMod p)[X] :=
  (1 + X ^ 2) ^ (Multiplicative.toAdd c).2.1.val * (1 + X) ^ (Multiplicative.toAdd c).2.2.val

theorem coeff_one_add_X_sq_pow (j : ℕ) :
    ((1 + X ^ 2 : (ZMod p)[X]) ^ j).coeff 2 = j := by
  have he : (1 + X ^ 2 : (ZMod p)[X]) ^ j = expand (ZMod p) 2 ((1 + X) ^ j) := by
    rw [map_pow, map_add, map_one, expand_X]
  rw [he, coeff_expand (by norm_num)]
  simp [coeff_one_add_X_pow]

theorem exists_mul_eq (f : (ZMod p)[X]) (hf : ¬ (X : (ZMod p)[X]) ^ 3 ∣ f) :
    ∃ q r : (ZMod p)[X], q * f = X ^ 2 + r * X ^ 5 := by
  classical
  have hd := EuclideanDomain.gcd_dvd_right f ((X : (ZMod p)[X]) ^ 5)
  obtain ⟨e, -, he⟩ := (dvd_prime_pow Polynomial.prime_X 5).mp hd
  have he2 : e ≤ 2 := by
    by_contra hlt
    exact hf ((pow_dvd_pow X (by omega)).trans
      (he.symm.dvd.trans (EuclideanDomain.gcd_dvd_left f _)))
  obtain ⟨r, hr⟩ := he.dvd.trans (pow_dvd_pow (X : (ZMod p)[X]) he2)
  rw [EuclideanDomain.gcd_eq_gcd_ab] at hr
  refine ⟨EuclideanDomain.gcdA f (X ^ 5) * r, -(EuclideanDomain.gcdB f (X ^ 5) * r), ?_⟩
  rw [hr]; ring

theorem smul_of_eq {k : ℕ} (hk : k ≤ 5) {q f r : (ZMod p)[X]} (h : q * f = X ^ 2 + r * X ^ 5)
    (z : R p k) : f • q • z = (X : (ZMod p)[X]) ^ 2 • z := by
  rw [smul_smul, mul_comm, h, add_smul, mul_smul, X_pow_smul_R p hk, smul_zero, add_zero]

/-- Endomorphisms preserving `T²R₅u ⊕ R₃w`. -/
def presW : Submonoid (Module.End (ZMod p)[X] (At p)) where
  carrier := {f | ∀ x : At p, (∃ r, x.1 = (X : (ZMod p)[X]) ^ 2 • r) → x.2.1 = 0 →
    (∃ r, (f x).1 = (X : (ZMod p)[X]) ^ 2 • r) ∧ (f x).2.1 = 0}
  one_mem' := fun _ h1 h2 => ⟨h1, h2⟩
  mul_mem' := fun {_ g} hf hg x h1 h2 => hf (g x) (hg x h1 h2).1 (hg x h1 h2).2

/-- Endomorphisms `f` with `f - 1` mapping `Ã` into `TÃ`. -/
def lowers : Submonoid (Module.End (ZMod p)[X] (At p)) where
  carrier := {f | ∀ x, ∃ y, f x = x + (X : (ZMod p)[X]) • y}
  one_mem' := fun x => ⟨0, by simp⟩
  mul_mem' := fun {f g} hf hg x => by
    obtain ⟨y1, h1⟩ := hg x
    obtain ⟨y2, h2⟩ := hf (g x)
    exact ⟨y1 + y2, by rw [mul_apply_eq_comp, h2, h1, smul_add, add_assoc]⟩

/-- `1 + x + ⋯ + x^{p^k - 1} = (x - 1)^{p^k - 1}` in characteristic `p`. -/
theorem geom_sum_X_eq (k : ℕ) :
    ∑ i ∈ Finset.range (p ^ k), (X : (ZMod p)[X]) ^ i = (X - 1) ^ (p ^ k - 1) := by
  have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
  apply mul_right_cancel₀ hne
  rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos),
    sub_pow_char_pow, one_pow]

theorem X_pow_smul_At {n : ℕ} (h : 5 ≤ n) (z : At p) : ((X : (ZMod p)[X]) ^ n) • z = 0 :=
  Prod.ext (X_pow_smul_R p h _)
    (Prod.ext (X_pow_smul_R p (by omega) _) (X_pow_smul_R p (by omega) _))

/-! ### Commutators with elements of `Ã` -/

variable [Fact (p ≠ 2)]

theorem two_ne_zero_zmod : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact (Fact.out : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)

/-- If `p ∣ k` then `p ∣ binom(k, 2)` (`p` odd). -/
theorem choose_two_cast_eq_zero {k : ℕ} (hk : (k : ZMod p) = 0) :
    ((k.choose 2 : ℕ) : ZMod p) = 0 := by
  have e : k.choose 2 * 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  have e' := congrArg (Nat.cast : ℕ → ZMod p) e
  push_cast at e'
  rw [hk, zero_mul] at e'
  exact (mul_eq_zero.mp e').resolve_right (two_ne_zero_zmod p)

theorem ofA_add (α β : At p) : ofA p (α + β) = ofA p α * ofA p β := by
  rw [ofA, ofAdd_add, map_mul]; rfl

theorem ofA_nsmul (n : ℕ) (α : At p) : ofA p (n • α) = ofA p α ^ n := by
  rw [ofA, ofAdd_nsmul, map_pow]; rfl

theorem ofA_zsmul (n : ℤ) (α : At p) : ofA p (n • α) = ofA p α ^ n := by
  rw [ofA, ofAdd_zsmul, map_zpow]; rfl

theorem ofA_inv (δ : At p) : (ofA p δ)⁻¹ = ofA p (-δ) := by
  rw [inv_eq_iff_mul_eq_one, ← ofA_add, add_neg_cancel]; rfl

/-- `[α, x] = α - α^x`, for `α ∈ Ã` (in Lean's `P`, the opposite of the paper's group). -/
theorem comm_ofA (α : At p) (x : P p) : ⁅ofA p α, x⁆ = ofA p (α - actEnd p x.right α) := by
  rw [commutatorElement_def]
  refine SemidirectProduct.ext ?_ ?_
  · have : (ofA p α * x * (ofA p α)⁻¹ * x⁻¹).left =
        Multiplicative.ofAdd α * x.left * actP p x.right (Multiplicative.ofAdd α)⁻¹ *
          x.left⁻¹ := by
      simp [ofA, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    rw [this, mul_right_comm, mul_inv_cancel_right, map_inv]
    change _ = Multiplicative.ofAdd (α - actEnd p x.right α)
    rw [ofAdd_sub, div_eq_mul_inv]
    rfl
  · have : (ofA p (α - actEnd p x.right α)).right = 1 := rfl
    rw [this]
    simp [ofA]

theorem actEnd_mem {M : Submonoid (Module.End (ZMod p)[X] (At p))} (ha : aEnd p ∈ M)
    (hs : sEnd p ∈ M) (ht : tEnd p ∈ M) (c : C p) : actEnd p c ∈ M :=
  mul_mem (mul_mem (pow_mem ha _) (pow_mem hs _)) (pow_mem ht _)

theorem comm_mem_zpowers {ζ α : At p} (x : P p)
    (h : actEnd p x.right ∈ moveBy p (AddSubgroup.zmultiples ζ) α) :
    ⁅ofA p α, x⁆ ∈ Subgroup.zpowers (ofA p ζ) := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h.2
  rw [comm_ofA, ← neg_sub, ← hn, ← neg_zsmul, ofA_zsmul]
  exact Subgroup.zpow_mem_zpowers _ _

theorem v_moveBy (c : C p) : actEnd p c ∈ moveBy p (AddSubgroup.zmultiples (zA p)) (vA p) := by
  apply actEnd_mem
  · exact mem_moveBy_zmultiples p (aEnd_zA p) (by
      rw [aEnd_vA, add_sub_cancel_left]; exact AddSubgroup.mem_zmultiples _)
  · exact mem_moveBy_zmultiples p (sEnd_zA p) (by rw [sEnd_vA, sub_self]; exact zero_mem _)
  · exact mem_moveBy_zmultiples p (tEnd_zA p) (by rw [tEnd_vA, sub_self]; exact zero_mem _)

theorem tau_moveBy (n : ℕ) (c : C p) :
    actEnd p c ∈ moveBy p (AddSubgroup.zmultiples (zetaA p n)) (tauA p n) := by
  apply actEnd_mem
  · exact mem_moveBy_zmultiples p (aEnd_zetaA p n)
      (by rw [aEnd_tauA, sub_self]; exact zero_mem _)
  · exact mem_moveBy_zmultiples p (sEnd_zetaA p n)
      (by rw [sEnd_tauA, sub_self]; exact zero_mem _)
  · exact mem_moveBy_zmultiples p (tEnd_zetaA p n) (by
      rw [tEnd_tauA, add_sub_cancel_left]; exact AddSubgroup.mem_zmultiples _)

theorem ofA_tauA (n : ℕ) : y p * m p ^ n * v p = ofA p (tauA p n) := by
  rw [y, m, v, ← ofA_nsmul, ← ofA_add, ← ofA_add]; simp [tauA]

theorem ofA_zetaA (n : ℕ) : z₁ p * z₀ p ^ n = ofA p (zetaA p n) := by
  rw [z₁, z₀, ← ofA_nsmul, ← ofA_add]; simp [zetaA]

/-- Prop. 3.2(c): `[t_i, x] ∈ Z_i` for all `x ∈ P`. (Lean's `P` is the opposite of the paper's
group, so Lean's `⁅t_i, x⁆` is the inverse of a paper commutator; it lies in the same `Z_i`.) -/
theorem prop_P_c (i : Option (ZMod p)) (x : P p) : ⁅ti p i, x⁆ ∈ Zi p i := by
  match i with
  | none =>
    have h1 : ti p none = ofA p (tauA p 0) := by rw [← ofA_tauA, pow_zero, mul_one]; rfl
    have h2 : Zi p none = Subgroup.zpowers (ofA p (zetaA p 0)) := by
      rw [← ofA_zetaA, pow_zero, mul_one]; rfl
    rw [h1, h2]
    exact comm_mem_zpowers p x (tau_moveBy p 0 _)
  | some i =>
    by_cases hi : i = 0
    · have h1 : ti p (some i) = ofA p (vA p) := by simp [ti, ni, hi, v, vA]
      have h2 : Zi p (some i) = Subgroup.zpowers (ofA p (zA p)) := by simp [Zi, hi, z₀, zA]
      rw [h1, h2]
      exact comm_mem_zpowers p x (v_moveBy p _)
    · have h1 : ti p (some i) = ofA p (tauA p i.val) := by rw [← ofA_tauA]; simp [ti, ni, hi]
      have h2 : Zi p (some i) = Subgroup.zpowers (ofA p (zetaA p i.val)) := by
        rw [← ofA_zetaA]; simp [Zi, hi]
      rw [h1, h2]
      exact comm_mem_zpowers p x (tau_moveBy p _ _)

/-! ### Prop. 3.2(b) -/

theorem ofA_mem_center {α : At p} (ha : aEnd p α = α) (hs : sEnd p α = α) (ht : tEnd p α = α) :
    ofA p α ∈ Subgroup.center (P p) := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hz : ∀ {f : Module.End (ZMod p)[X] (At p)}, f α = α → f ∈ moveBy p ⊥ α := fun hf =>
    ⟨fun h hh => by rw [AddSubgroup.mem_bot.mp hh, map_zero],
      by rw [hf, sub_self]; exact zero_mem _⟩
  have h := (actEnd_mem p (hz ha) (hz hs) (hz ht) g.right).2
  rw [AddSubgroup.mem_bot] at h
  have hc : ⁅ofA p α, g⁆ = 1 := by
    rw [comm_ofA, ← neg_sub, h, neg_zero]; rfl
  exact (commutatorElement_eq_one_iff_mul_comm.mp hc).symm

theorem z₀_mem_center : z₀ p ∈ Subgroup.center (P p) :=
  ofA_mem_center p (aEnd_zA p) (sEnd_zA p) (tEnd_zA p)

theorem actEnd_vA (c : C p) :
    actEnd p c (vA p) = vA p + (Multiplicative.toAdd c).1.val • zA p := by
  have fixpow : ∀ (f : Module.End (ZMod p)[X] (At p)), f (vA p) = vA p →
      ∀ n : ℕ, (f ^ n) (vA p) = vA p := by
    intro f hf n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ f n]
      change (f ^ n) (f (vA p)) = vA p
      rw [hf, ih]
  have apow : ∀ n : ℕ, (aEnd p ^ n) (vA p) = vA p + n • zA p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (aEnd p) n]
      change aEnd p ((aEnd p ^ n) (vA p)) = _
      rw [ih, map_add, map_nsmul, aEnd_vA, aEnd_zA, add_assoc, succ_nsmul' (zA p) n]
  change (aEnd p ^ _) ((sEnd p ^ _) ((tEnd p ^ _) (vA p))) = _
  rw [fixpow _ (tEnd_vA p), fixpow _ (sEnd_vA p), apow]

omit [Fact (p ≠ 2)] in
theorem nsmul_zA_eq_zero_iff (n : ℕ) : n • zA p = 0 ↔ p ∣ n := by
  have hT : T p 5 ^ 4 ≠ 0 := T_pow_ne_zero p (by norm_num)
  have e : n • zA p = ((n : ZMod p) • T p 5 ^ 4, 0, 0) := by
    rw [zA, Nat.cast_smul_eq_nsmul]; simp
  rw [e, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    exact (smul_eq_zero.mp (congrArg Prod.fst h)).resolve_right hT
  · intro h
    rw [h, zero_smul]; rfl

/-- The exponent of `a`, modulo `p`. -/
def expA : P p →* Multiplicative (ZMod p) :=
  (AddMonoidHom.toMultiplicative
    ((redBeta p).toAddMonoidHom.comp
      (AddMonoidHom.fst (ZMod (p ^ gammaP p)) (ZMod p × ZMod (p ^ tauP p))))).comp
    SemidirectProduct.rightHom

theorem centralizer_v : Subgroup.centralizer {v p} = (expA p).ker := by
  ext x
  have h1 : x ∈ Subgroup.centralizer {v p} ↔ ⁅ofA p (vA p), x⁆ = 1 := by
    rw [Subgroup.mem_centralizer_singleton_iff, commutatorElement_eq_one_iff_mul_comm]
    exact eq_comm
  have h2 : x ∈ (expA p).ker ↔ p ∣ (Multiplicative.toAdd x.right).1.val :=
    redBeta_eq_zero_iff p _
  rw [h1, h2, ← nsmul_zA_eq_zero_iff, comm_ofA, actEnd_vA, sub_add_cancel_left]
  constructor
  · intro h
    have := congrArg (fun q : P p => Multiplicative.toAdd q.left) h
    exact neg_eq_zero.mp this
  · intro h
    rw [h, neg_zero]; rfl

/-- Prop. 3.2(b): `Z ≤ Z(P)`, and `C_P(v)` has index `p` and contains `N`. -/
theorem prop_P_b :
    Z p ≤ Subgroup.center (P p) ∧
    (Subgroup.centralizer {v p}).index = p ∧ N p ≤ Subgroup.centralizer {v p} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Z, Subgroup.closure_le]
    rintro x (rfl | hx)
    · exact z₀_mem_center p
    · rw [Set.mem_singleton_iff] at hx
      have : x = ofA p (zetaA p 0) := by rw [hx, ← ofA_zetaA, pow_zero, mul_one]
      rw [this]
      exact ofA_mem_center p (aEnd_zetaA p 0) (sEnd_zetaA p 0) (tEnd_zetaA p 0)
  · have hs : Function.Surjective (expA p) := by
      intro k
      obtain ⟨i, hi⟩ := ZMod.castHom_surjective (dvd_pow_self p (gammaP_pos p).ne')
        (Multiplicative.toAdd k)
      exact ⟨ofC p (Multiplicative.ofAdd (i, 0, 0)), congrArg Multiplicative.ofAdd hi⟩
    rw [centralizer_v, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]
    exact Nat.card_zmod p
  · intro x hx
    rw [centralizer_v]
    have h := ((mem_N p).mp hx).2.1
    change redBeta p (Multiplicative.toAdd x.right).1 = 0
    rw [h, map_zero]

/-- Prop. 3.2(b): `[v, x] = z₀^l`, `l` the exponent of `a` in `x`. `P` is the opposite of the
paper's group, so the paper's `[v, x] = v⁻¹x⁻¹vx` is `⁅x, v⁆` here. -/
theorem comm_v (x : P p) : ⁅x, v p⁆ = z₀ p ^ (Multiplicative.toAdd x.right).1.val := by
  have h : ⁅v p, x⁆ = ofA p (vA p - actEnd p x.right (vA p)) := comm_ofA p (vA p) x
  rw [← commutatorElement_inv, h, actEnd_vA, sub_add_cancel_left, ofA_inv, neg_neg, ofA_nsmul]
  rfl

/-! ### The valuation equation (2) and conjugacy outside `S` -/

/-- The case `i ≠ 0` of the valuation equation (2) (`eq:val`) of the paper, for `R₃`: if `c` has non-trivial
`s`-coordinate, then `1 - c` does not vanish modulo `T³`. -/
theorem not_X_cube_dvd (c : C p) (hc : (Multiplicative.toAdd c).2.1 ≠ 0) :
    ¬ (X : (ZMod p)[X]) ^ 3 ∣ 1 - actPoly p c := by
  intro h
  rw [X_pow_dvd_iff] at h
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  obtain ⟨g, hg⟩ : (X : (ZMod p)[X]) ^ 2 ∣
      (1 + X ^ 2) ^ (Multiplicative.toAdd c).2.1.val - 1 := by
    have := sub_dvd_pow_sub_pow (1 + X ^ 2 : (ZMod p)[X]) 1 (Multiplicative.toAdd c).2.1.val
    rwa [add_sub_cancel_left, one_pow] at this
  have hg0 : g.coeff 0 = (Multiplicative.toAdd c).2.1 := by
    have h' := congrArg (fun f : (ZMod p)[X] => f.coeff 2) hg
    simp only [coeff_sub, coeff_one_add_X_sq_pow, coeff_X_pow_mul', le_refl, ite_true,
      Nat.sub_self, coeff_one] at h'
    simpa using h'.symm
  have hA : (1 + X ^ 2 : (ZMod p)[X]) ^ (Multiplicative.toAdd c).2.1.val = 1 + X ^ 2 * g := by
    rw [← hg]; ring
  have e : 1 - actPoly p c = (1 - (1 + X) ^ (Multiplicative.toAdd c).2.2.val) -
      X ^ 2 * (g * (1 + X) ^ (Multiplicative.toAdd c).2.2.val) := by
    rw [actPoly, hA]; ring
  rw [e] at h1 h2
  have hk : ((Multiplicative.toAdd c).2.2.val : ZMod p) = 0 := by
    simpa [coeff_one, coeff_one_add_X_pow, coeff_X_pow_mul'] using h1
  simp only [coeff_sub, coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self, mul_coeff_zero, hg0,
    coeff_one_add_X_pow, choose_two_cast_eq_zero p hk] at h2
  simp [coeff_one] at h2
  exact hc h2

theorem actEnd_u (c : C p) (α : R p 5) : actEnd p c (α, 0, 0) = (actPoly p c • α, 0, 0) := by
  have hs : ∀ (n : ℕ) (α : R p 5), (sEnd p ^ n) (α, 0, 0) =
      ((1 + X ^ 2 : (ZMod p)[X]) ^ n • α, 0, 0) := by
    intro n α
    rw [sEnd_pow_apply, smul_zero]
  have ha : ∀ (n : ℕ) (α : R p 5), (aEnd p ^ n) (α, 0, 0) = (α, 0, 0) := by
    intro n α
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ (aEnd p) n]
      change (aEnd p ^ n) (aEnd p (α, 0, 0)) = _
      have : aEnd p ((α, 0, 0) : At p) = (α, 0, 0) := by simp [aEnd_apply]
      rw [this, ih]
  change (aEnd p ^ _) ((sEnd p ^ _) ((tEnd p ^ _) (α, 0, 0))) = _
  have ht : ∀ n : ℕ, (tEnd p ^ n) ((α, 0, 0) : At p) =
      ((1 + X : (ZMod p)[X]) ^ n • α, 0, 0) := by
    intro n; rw [tEnd_pow_apply]; simp
  rw [ht, hs, ha, smul_smul, actPoly]

theorem actEnd_presW (c : C p) : actEnd p c ∈ presW p := by
  apply actEnd_mem
  · rintro ⟨α, β, γ⟩ ⟨r, hr⟩ hβ
    change α = _ at hr
    change β = 0 at hβ
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective γ
    have hm : mulT p 3 2 (by norm_num) (Ideal.Quotient.mk _ f) =
        (X : (ZMod p)[X]) ^ 2 • (f • (1 : R p 5)) := by
      have : mulT p 3 2 (by norm_num) (Ideal.Quotient.mk _ f) = f • T p 5 ^ 2 := rfl
      rw [this, T_pow_eq_smul, smul_comm]
    rw [aEnd_apply, hr, hβ, map_zero, neg_zero, zero_add, hm, ← smul_add]
    exact ⟨⟨_, rfl⟩, rfl⟩
  · rintro ⟨α, β, γ⟩ ⟨r, hr⟩ hβ
    change α = _ at hr
    refine ⟨⟨(1 + X ^ 2 : (ZMod p)[X]) • r, ?_⟩, hβ⟩
    change (1 + X ^ 2 : (ZMod p)[X]) • α = _
    rw [hr, smul_comm]
  · rintro ⟨α, β, γ⟩ ⟨r, hr⟩ hβ
    change α = _ at hr
    change β = 0 at hβ
    refine ⟨⟨(1 + X : (ZMod p)[X]) • r, ?_⟩, ?_⟩
    · change (1 + X : (ZMod p)[X]) • α = _
      rw [hr, smul_comm]
    · change (1 + X : (ZMod p)[X]) • β = 0
      rw [hβ, smul_zero]

/-- The image of `1 - c`. -/
def imC (c : C p) : Submodule (ZMod p)[X] (At p) := LinearMap.range (1 - actEnd p c)

theorem zA_vA_mem_imC (c : C p) (hc : (Multiplicative.toAdd c).2.1 ≠ 0) :
    zA p ∈ imC p c ∧ vA p ∈ imC p c := by
  obtain ⟨q, r, h⟩ := exists_mul_eq p _ (not_X_cube_dvd p c hc)
  have hu : ∀ z : R p 5, (((X : (ZMod p)[X]) ^ 2 • z, 0, 0) : At p) ∈ imC p c := by
    intro z
    refine ⟨(q • z, 0, 0), ?_⟩
    change ((q • z, 0, 0) : At p) - actEnd p c (q • z, 0, 0) = _
    rw [actEnd_u, ← smul_of_eq p le_rfl h z, sub_smul, one_smul]
    simp
    rfl
  constructor
  · have : zA p = (((X : (ZMod p)[X]) ^ 2 • T p 5 ^ 2, 0, 0) : At p) := by
      rw [X_smul_R, ← pow_add]; rfl
    rw [this]; exact hu _
  · let g : At p := (0, 0, q • (1 : R p 3))
    obtain ⟨⟨z, hz⟩, hy⟩ := actEnd_presW p c g ⟨0, by simp [g]⟩ rfl
    have hw : (actEnd p c g).2.2 = actPoly p c • q • (1 : R p 3) := wc_actEnd p c g
    have e : vA p = ((1 - actEnd p c : Module.End (ZMod p)[X] (At p)) g) +
        ((X : (ZMod p)[X]) ^ 2 • z, 0, 0) := by
      change vA p = (g - actEnd p c g) + _
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : R p 5) = (0 - (actEnd p c g).1) + _
        rw [hz]; simp
      · change (0 : R p 2) = (0 - (actEnd p c g).2.1) + 0
        rw [hy]; simp
      · change T p 3 ^ 2 = (q • (1 : R p 3) - (actEnd p c g).2.2) + 0
        rw [hw, T_pow_eq_smul, ← smul_of_eq p (by norm_num) h, sub_smul, one_smul, add_zero]
    rw [e]
    exact add_mem ⟨g, rfl⟩ (hu z)

/-- Prop. 3.2(d), in the form used for the idempotents `D_i` (Lemma 4.6): for `c` with
`φ(c) ≠ 0`, `z₀ ∈ (1 - c)(R₅u)` and `v ∈ (1 - c)(R₅u ⊕ R₃w)`. -/
theorem zA_vA_mem_imC_sub (c : C p) (hc : (Multiplicative.toAdd c).2.1 ≠ 0) :
    (∃ α : R p 5, zA p = (1 - actEnd p c : Module.End (ZMod p)[X] (At p)) (α, 0, 0)) ∧
    (∃ (α : R p 5) (γ : R p 3),
      vA p = (1 - actEnd p c : Module.End (ZMod p)[X] (At p)) (α, 0, γ)) := by
  obtain ⟨q, r, h⟩ := exists_mul_eq p _ (not_X_cube_dvd p c hc)
  have hu : ∀ z : R p 5, (((X : (ZMod p)[X]) ^ 2 • z, 0, 0) : At p) =
      (1 - actEnd p c : Module.End (ZMod p)[X] (At p)) (q • z, 0, 0) := by
    intro z
    symm
    change ((q • z, 0, 0) : At p) - actEnd p c (q • z, 0, 0) = _
    rw [actEnd_u, ← smul_of_eq p le_rfl h z, sub_smul, one_smul]
    simp
    rfl
  constructor
  · refine ⟨q • T p 5 ^ 2, ?_⟩
    have : zA p = (((X : (ZMod p)[X]) ^ 2 • T p 5 ^ 2, 0, 0) : At p) := by
      rw [X_smul_R, ← pow_add]; rfl
    rw [this, hu]
  · let g : At p := (0, 0, q • (1 : R p 3))
    obtain ⟨⟨z, hz⟩, hy⟩ := actEnd_presW p c g ⟨0, by simp [g]⟩ rfl
    have hw : (actEnd p c g).2.2 = actPoly p c • q • (1 : R p 3) := wc_actEnd p c g
    have e : vA p = ((1 - actEnd p c : Module.End (ZMod p)[X] (At p)) g) +
        ((X : (ZMod p)[X]) ^ 2 • z, 0, 0) := by
      change vA p = (g - actEnd p c g) + _
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : R p 5) = (0 - (actEnd p c g).1) + _
        rw [hz]; simp
      · change (0 : R p 2) = (0 - (actEnd p c g).2.1) + 0
        rw [hy]; simp
      · change T p 3 ^ 2 = (q • (1 : R p 3) - (actEnd p c g).2.2) + 0
        rw [hw, T_pow_eq_smul, ← smul_of_eq p (by norm_num) h, sub_smul, one_smul, add_zero]
    refine ⟨q • z, q • (1 : R p 3), ?_⟩
    rw [e, hu, ← map_add]
    congr 1
    simp [g]

theorem mul_ofA (x : P p) (δ : At p) : x * ofA p δ = ofA p (actEnd p x.right δ) * x := by
  refine SemidirectProduct.ext ?_ ?_
  · change x.left * actP p x.right (Multiplicative.ofAdd δ) =
      actP p x.right (Multiplicative.ofAdd δ) * actP p 1 x.left
    rw [map_one, MulAut.one_apply, mul_comm]
  · change x.right * 1 = 1 * x.right
    rw [mul_one, one_mul]

theorem isConj_mul_ofA {x : P p} {δ : At p} (h : actEnd p x.right δ ∈ imC p x.right) :
    IsConj x (x * ofA p δ) := by
  obtain ⟨α, hα⟩ := h
  rw [isConj_iff]
  refine ⟨ofA p α, ?_⟩
  have h1 : ⁅ofA p α, x⁆ = ofA p (actEnd p x.right δ) := by
    rw [comm_ofA, ← hα]; rfl
  rw [mul_ofA, ← h1, commutatorElement_def, inv_mul_cancel_right]

/-- Prop. 3.2(d): for `x ∉ S`, `x` is conjugate to `x z₀` and to `x vⁿ` for every `n`
(in particular to `x v^ε`, `ε ∈ 𝔽_p^×`). Lean's `x * vⁿ` is the paper's `vⁿx` (opposite group),
which is conjugate to the paper's `xvⁿ`. -/
theorem prop_P_d (x : P p) (hx : x ∉ S p) :
    IsConj x (x * z₀ p) ∧ ∀ n : ℕ, IsConj x (x * v p ^ n) := by
  have hc : (Multiplicative.toAdd x.right).2.1 ≠ 0 := fun h => hx h
  obtain ⟨hz, hv⟩ := zA_vA_mem_imC p x.right hc
  have hcz : actEnd p x.right (zA p) ∈ imC p x.right := by
    have : actEnd p x.right (zA p) =
        zA p - (1 - actEnd p x.right : Module.End (ZMod p)[X] (At p)) (zA p) := by
      change _ = zA p - (zA p - actEnd p x.right (zA p))
      rw [sub_sub_cancel]
    rw [this]
    exact sub_mem hz ⟨zA p, rfl⟩
  have hcv : actEnd p x.right (vA p) ∈ imC p x.right := by
    rw [actEnd_vA]
    exact add_mem hv (nsmul_mem hz _)
  refine ⟨isConj_mul_ofA p hcz, fun n => ?_⟩
  have : v p ^ n = ofA p (n • vA p) := (ofA_nsmul p n (vA p)).symm
  rw [this]
  apply isConj_mul_ofA
  rw [map_nsmul]
  exact nsmul_mem hcv n

/-! ### The exponent of `P` (Prop. 3.2(a)) -/

theorem actEnd_lowers (c : C p) : actEnd p c ∈ lowers p := by
  have hT : ∀ n, T p 5 ^ (n + 1) = (X : (ZMod p)[X]) • T p 5 ^ n := fun n => by
    rw [T_pow_eq_smul, T_pow_eq_smul, smul_smul, ← pow_succ']
  apply actEnd_mem
  · rintro ⟨α, β, γ⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective β
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective γ
    refine ⟨(-(f • T p 5 ^ 3) + g • T p 5 ^ 1, 0, 0), ?_⟩
    rw [aEnd_apply]
    have h4 : mulT p 2 4 (by norm_num) (Ideal.Quotient.mk _ f) = f • T p 5 ^ 4 := rfl
    have h2 : mulT p 3 2 (by norm_num) (Ideal.Quotient.mk _ g) = g • T p 5 ^ 2 := rfl
    rw [h4, h2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change _ = α + (X : (ZMod p)[X]) • (-(f • T p 5 ^ 3) + g • T p 5 ^ 1)
      rw [smul_add, smul_neg, smul_comm (X : (ZMod p)[X]) f, smul_comm (X : (ZMod p)[X]) g,
        ← hT, ← hT]
    · change _ = _ + (X : (ZMod p)[X]) • (0 : R p 2)
      rw [smul_zero, add_zero]
    · change _ = _ + (X : (ZMod p)[X]) • (0 : R p 3)
      rw [smul_zero, add_zero]
  · rintro ⟨α, β, γ⟩
    refine ⟨((X : (ZMod p)[X]) • α, 0, (X : (ZMod p)[X]) • γ), ?_⟩
    have := sEnd_pow_apply p 1 α β γ
    rw [pow_one, pow_one] at this
    rw [this]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (1 + X ^ 2 : (ZMod p)[X]) • α = α + (X : (ZMod p)[X]) • (X : (ZMod p)[X]) • α
      rw [add_smul, one_smul, smul_smul, ← pow_two]
    · change β = β + (X : (ZMod p)[X]) • (0 : R p 2)
      rw [smul_zero, add_zero]
    · change (1 + X ^ 2 : (ZMod p)[X]) • γ = γ + (X : (ZMod p)[X]) • (X : (ZMod p)[X]) • γ
      rw [add_smul, one_smul, smul_smul, ← pow_two]
  · intro x
    refine ⟨x, ?_⟩
    have := tEnd_pow_apply p 1 x
    rw [pow_one, pow_one] at this
    rw [this, add_smul, one_smul]

theorem sub_one_pow_apply (c : C p) (n : ℕ) (x : At p) :
    ∃ y, ((actEnd p c - 1) ^ n) x = ((X : (ZMod p)[X]) ^ n) • y := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := actEnd_lowers p c y
    refine ⟨z, ?_⟩
    rw [pow_succ' (actEnd p c - 1) n, mul_apply_eq_comp, hy, map_smul, LinearMap.sub_apply,
      one_apply_eq_self,
      hz, add_sub_cancel_left, smul_smul, ← pow_succ]

theorem geom_sum_actEnd (c : C p) (k : ℕ) :
    ∑ i ∈ Finset.range (p ^ k), actEnd p c ^ i = (actEnd p c - 1) ^ (p ^ k - 1) := by
  let φ : ZMod p →+* Module.End (ZMod p)[X] (At p) :=
    (algebraMap (ZMod p)[X] (Module.End (ZMod p)[X] (At p))).comp Polynomial.C
  let ev := Polynomial.eval₂RingHom' φ (actEnd p c) (fun a => Algebra.commute_algebraMap_left (Polynomial.C a) (actEnd p c))
  have hX : ev X = actEnd p c := eval₂_X _ _
  have := congrArg ev (geom_sum_X_eq p k)
  simpa only [map_sum, map_pow, map_sub, map_one, hX] using this

/-- The `Ã`-component of `x^n`. -/
theorem left_pow (x : P p) (n : ℕ) : Multiplicative.toAdd (x ^ n).left =
    (∑ i ∈ Finset.range n, actEnd p x.right ^ i) (Multiplicative.toAdd x.left) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' x n, Finset.sum_range_succ', pow_zero, LinearMap.add_apply,
      one_apply_eq_self]
    change Multiplicative.toAdd x.left + actEnd p x.right (Multiplicative.toAdd (x ^ n).left) = _
    rw [ih, ← mul_apply_eq_comp, Finset.mul_sum, add_comm]
    simp only [pow_succ']

/-- Prop. 3.2(a): the exponent of `P` divides `p^β`. -/
theorem pow_gammaP_eq_one (x : P p) : x ^ (p ^ gammaP p) = 1 := by
  have h9 : 9 ≤ p ^ gammaP p :=
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left (three_le_p p) 2
      _ ≤ p ^ gammaP p := Nat.pow_le_pow_right hp.out.pos (two_le_gammaP p)
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    rw [left_pow, geom_sum_actEnd]
    obtain ⟨z, hz⟩ := sub_one_pow_apply p x.right (p ^ gammaP p - 1) (Multiplicative.toAdd x.left)
    rw [hz, X_pow_smul_At p (by omega)]
    rfl
  · have h1 : (x ^ (p ^ gammaP p)).right = x.right ^ (p ^ gammaP p) :=
      map_pow SemidirectProduct.rightHom x _
    rw [h1]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact nsmul_zmod_eq_zero dvd_rfl _
    · exact nsmul_zmod_eq_zero (dvd_pow_self p (gammaP_pos p).ne') _
    · exact nsmul_zmod_eq_zero (pow_dvd_pow p (tauP_le_gammaP p)) _

end OddIso
