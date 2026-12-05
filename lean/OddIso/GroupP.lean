module

public import Mathlib

@[expose] public section

/-!
# Section 3 of the paper: the `p`-group `P` (core definitions)

Construction 3.1 (`con:P`) for an odd prime `p`: `R_k = 𝔽_p[T]/(T^k)`,
`Ã = R₅u ⊕ R₂y ⊕ R₃w`, `C = ⟨a⟩ × ⟨s⟩ × ⟨t⟩` with `|a| = p^β`, `|s| = p`, `|t| = p^τ`, and
`P = Ã ⋊ C`, of order `p^(10 + 2β)`. Here `β = 3`, `τ = 2` if `p = 3` and `β = 2`, `τ = 1`
if `p ≥ 5` (`gammaP`, `tauP`).

Ported from `odd-iso-lean` `OddIso/GroupP.lean` (the case `p = 3`), lines 1–519, with
`ZMod 3 → ZMod p`, `27 → p^β`, `9 → p^τ`, `t³ → t^p`, and the index set
`I = {0, ∞} ∪ 𝔽_p^×` encoded as `Option (ZMod p)` (`none = ∞`).

Encoding (as in the old file):
* `Ã` is the additive group `R 5 × R 2 × R 3`, so `u = (1,0,0)`, `y = (0,1,0)`, `w = (0,0,1)`;
* `C` is `Multiplicative (ZMod (p^β) × ZMod p × ZMod (p^τ))`, coordinates `(a, s, t)`;
* `P` is Mathlib's `SemidirectProduct` with a *left* action. The paper uses a *right* action
  of `C` on `Ã`; as `C` is abelian, the same formulas give a left action, and Lean's `P` is
  the opposite of the paper's group (products reversed).

The action is built from three commuting `𝔽_p[T]`-linear maps of `Ã`:
* `s` (`sEnd`): multiplication by `1 + T²` on `R₅u` and `R₃w`, identity on `R₂y`;
* `t` (`tEnd`): multiplication by `1 + T` on all three summands;
* `a` (`aEnd`): `α ↦ α + D α`, where `D u = 0`, `D y = -T⁴u`, `D w = T²u`.
On `Ã`: `a^p = 1` (as `D² = 0`), `s^p = 1` (as `T^{2p} = 0` on `R₅`) and `t^{p^τ} = 1`
(as `(1 + T)^{p^τ} = 1 + T^{p^τ}` and `p^τ ≥ 5`).
-/

noncomputable section

namespace OddIso

open Polynomial
open scoped commutatorElement

/-- The paper's `e`: `e = 2` if `p = 3`, `e = 1` otherwise; `|t| = p^e`, and `t^{p^e}` acts
trivially on `Ã`. (Called `τ` in the code.) -/
def tauP (p : ℕ) : ℕ := if p = 3 then 2 else 1

theorem tauP_pos (p : ℕ) : 0 < tauP p := by unfold tauP; split_ifs <;> norm_num

/-- The parameter `γ` of Construction 3.1: `|a| = p^γ`. The paper allows any `γ ≥ 1` in
Sections 3 and 4; we require `e < γ`, which holds for the value `γ = e + 1 + val_p(q - 1)` of
Theorem A and is used for the exponent of `P` (`pow_gammaP_eq_one`). It is a class so that
the many declarations about `P` keep the shape `foo p`; the main theorem installs it locally. -/
class GammaP (p : ℕ) where
  /-- The exponent `γ`, `|a| = p^γ`. -/
  gam : ℕ
  tauP_lt_gam : tauP p < gam

/-- `γ`, with `|a| = p^γ`. -/
def gammaP (p : ℕ) [GammaP p] : ℕ := GammaP.gam p

theorem tauP_lt_gammaP (p : ℕ) [GammaP p] : tauP p < gammaP p := GammaP.tauP_lt_gam

theorem gammaP_pos (p : ℕ) [GammaP p] : 0 < gammaP p := by
  have := tauP_lt_gammaP p; omega

theorem two_le_gammaP (p : ℕ) [GammaP p] : 2 ≤ gammaP p := by
  have := tauP_lt_gammaP p; have := tauP_pos p; omega

theorem tauP_le_gammaP (p : ℕ) [GammaP p] : tauP p ≤ gammaP p := (tauP_lt_gammaP p).le

variable (p : ℕ) [hp : Fact p.Prime]

instance neZero_p : NeZero p := ⟨hp.out.ne_zero⟩

instance neZero_pow_gammaP [GammaP p] : NeZero (p ^ gammaP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

instance neZero_pow_tauP : NeZero (p ^ tauP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- `p ≥ 3` for an odd prime. -/
theorem three_le_p [hp2 : Fact (p ≠ 2)] : 3 ≤ p := by
  have h2 := hp.out.two_le
  have : p ≠ 2 := hp2.out
  omega

/-- `p^τ ≥ 5`: `9` for `p = 3`, `p` for `p ≥ 5`. -/
theorem five_le_pow_tauP [Fact (p ≠ 2)] : 5 ≤ p ^ tauP p := by
  have h3 := three_le_p p
  unfold tauP
  split_ifs with h
  · subst h; norm_num
  · rw [pow_one]
    rcases Nat.lt_or_ge p 5 with hlt | hge
    · exfalso
      interval_cases p
      · exact h rfl
      · exact (by decide : ¬ Nat.Prime 4) hp.out
    · exact hge

/-- `R k = 𝔽_p[T]/(T^k)`. -/
abbrev R (k : ℕ) : Type := (ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ k}

/-- The class of `T` in `R k`. -/
noncomputable def T (k : ℕ) : R p k := Ideal.Quotient.mk _ X

/-- `Ã = R₅u ⊕ R₂y ⊕ R₃w`. -/
abbrev At : Type := R p 5 × R p 2 × R p 3


/-- `C = ⟨a⟩ × ⟨s⟩ × ⟨t⟩ ≅ C_{p^γ} × C_p × C_{p^e}`. -/
abbrev C [GammaP p] : Type := Multiplicative (ZMod (p ^ gammaP p) × ZMod p × ZMod (p ^ tauP p))

/-! ### The action of `C` on `Ã` -/

/-- `X^n` kills `R k` when `k ≤ n`. -/
theorem X_pow_smul_R {k n : ℕ} (h : k ≤ n) (r : R p k) : ((X : (ZMod p)[X]) ^ n) • r = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have : ((X : (ZMod p)[X]) ^ n) • (Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ k}) f)
      = Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ k}) (X ^ n * f) := rfl
  rw [this, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact (pow_dvd_pow X h).mul_right f

theorem T_pow_eq_smul (k j : ℕ) : T p k ^ j = ((X : (ZMod p)[X]) ^ j) • (1 : R p k) := by
  rw [T, ← map_pow]
  change Ideal.Quotient.mk _ (X ^ j) = Ideal.Quotient.mk _ (X ^ j * 1)
  rw [mul_one]

/-- The `𝔽_p[T]`-linear map `R k → R 5` sending `1` to `T^j`, for `5 ≤ k + j`. -/
def mulT (k j : ℕ) (h : 5 ≤ k + j) : R p k →ₗ[(ZMod p)[X]] R p 5 :=
  Submodule.liftQ (Ideal.span {(X : (ZMod p)[X]) ^ k})
    (LinearMap.toSpanSingleton (ZMod p)[X] (R p 5) (T p 5 ^ j)) (by
      rw [Ideal.span, Submodule.span_le, Set.singleton_subset_iff]
      change ((X : (ZMod p)[X]) ^ k) • (T p 5 ^ j) = 0
      rw [T_pow_eq_smul, smul_smul, ← pow_add]
      exact X_pow_smul_R p h 1)

/-- `D u = 0`, `D y = -T⁴u`, `D w = T²u`. -/
def Dmap : Module.End (ZMod p)[X] (At p) :=
  (LinearMap.inl (ZMod p)[X] (R p 5) (R p 2 × R p 3)).comp
    ((LinearMap.coprod (-mulT p 2 4 (by norm_num)) (mulT p 3 2 (by norm_num))).comp
      (LinearMap.snd (ZMod p)[X] (R p 5) (R p 2 × R p 3)))

/-- The generator `a`: `α ↦ α + D α`. -/
def aEnd : Module.End (ZMod p)[X] (At p) := 1 + Dmap p

/-- The generator `s`: multiplication by `1 + T²` on `R₅u` and `R₃w`, identity on `R₂y`. -/
def sEnd : Module.End (ZMod p)[X] (At p) :=
  LinearMap.prodMap ((1 + X ^ 2 : (ZMod p)[X]) • LinearMap.id)
    (LinearMap.prodMap LinearMap.id ((1 + X ^ 2 : (ZMod p)[X]) • LinearMap.id))

/-- The generator `t`: multiplication by `1 + T`. -/
def tEnd : Module.End (ZMod p)[X] (At p) := (1 + X : (ZMod p)[X]) • 1

theorem Dmap_mul_Dmap : Dmap p * Dmap p = 0 := by
  refine LinearMap.ext fun x => ?_
  simp [Dmap]

/-- `(1 + D)^n = 1 + n D` when `D² = 0`. -/
theorem one_add_pow_of_mul_self_eq_zero {A : Type*} [Ring A] {D : A} (hD : D * D = 0)
    (n : ℕ) : (1 + D) ^ n = 1 + (n : A) * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have : (1 + (n : A) * D) * (1 + D) = 1 + ((n : A) + 1) * D + (n : A) * (D * D) := by
      noncomm_ring
    rw [this, hD, mul_zero, add_zero]
    push_cast; rfl

theorem natCast_p_End : ((p : ℕ) : Module.End (ZMod p)[X] (At p)) = 0 := by
  have h : ((p : ℕ) : (ZMod p)[X]) = 0 := CharP.cast_eq_zero (ZMod p)[X] p
  have := congrArg (algebraMap (ZMod p)[X] (Module.End (ZMod p)[X] (At p))) h
  simpa only [map_natCast, map_zero] using this

theorem aEnd_pow : aEnd p ^ p = 1 := by
  rw [aEnd, one_add_pow_of_mul_self_eq_zero (Dmap_mul_Dmap p), natCast_p_End, zero_mul,
    add_zero]

theorem sEnd_pow_apply (j : ℕ) (α : R p 5) (β : R p 2) (γ : R p 3) :
    (sEnd p ^ j) (α, β, γ) =
      ((1 + X ^ 2 : (ZMod p)[X]) ^ j • α, β, (1 + X ^ 2 : (ZMod p)[X]) ^ j • γ) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (sEnd p) n, mul_apply_eq_comp, ih]
    simp only [sEnd, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      pow_succ']

theorem sEnd_pow [Fact (p ≠ 2)] : sEnd p ^ p = 1 := by
  have h : (1 + X ^ 2 : (ZMod p)[X]) ^ p = 1 + X ^ (2 * p) := by
    rw [add_pow_char, one_pow, ← pow_mul]
  have h3 := three_le_p p
  refine LinearMap.ext fun ⟨α, β, γ⟩ => ?_
  rw [sEnd_pow_apply, h, add_smul, add_smul, X_pow_smul_R p (by omega),
    X_pow_smul_R p (by omega)]
  simp

theorem tEnd_pow_apply (k : ℕ) (x : At p) :
    (tEnd p ^ k) x = (1 + X : (ZMod p)[X]) ^ k • x := by
  rw [tEnd, _root_.smul_pow, one_pow]; rfl

theorem tEnd_pow [Fact (p ≠ 2)] : tEnd p ^ (p ^ tauP p) = 1 := by
  have h : (1 + X : (ZMod p)[X]) ^ (p ^ tauP p) = 1 + X ^ (p ^ tauP p) := by
    rw [add_pow_char_pow, one_pow]
  have h5 := five_le_pow_tauP p
  refine LinearMap.ext fun ⟨α, β, γ⟩ => ?_
  rw [tEnd_pow_apply, h]
  simp [add_smul, X_pow_smul_R p (show 5 ≤ p ^ tauP p from h5),
    X_pow_smul_R p (show 2 ≤ p ^ tauP p by omega), X_pow_smul_R p (show 3 ≤ p ^ tauP p by omega)]

theorem commute_tEnd (f : Module.End (ZMod p)[X] (At p)) : Commute f (tEnd p) := by
  rw [tEnd]
  exact (Commute.one_right f).smul_right _

theorem commute_aEnd_sEnd : Commute (aEnd p) (sEnd p) := by
  have hT : ∀ β : R p 2, ((X : (ZMod p)[X]) ^ 2) • mulT p 2 4 (by norm_num) β = 0 := fun β => by
    rw [← map_smul, X_pow_smul_R p le_rfl, map_zero]
  refine (Commute.one_left (sEnd p)).add_left ?_
  refine LinearMap.ext fun ⟨α, β, γ⟩ => ?_
  simp [Dmap, sEnd, add_smul, hT]
  exact ⟨(add_assoc _ _ _).symm, rfl⟩

theorem pow_val_add {M : Type*} [Monoid M] {n : ℕ} [NeZero n] {x : M} (hx : x ^ n = 1)
    (i j : ZMod n) : x ^ (i + j).val = x ^ i.val * x ^ j.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hx]

theorem pow_eq_one_of_dvd' {M : Type*} [Monoid M] {x : M} {n m : ℕ} (hx : x ^ n = 1)
    (h : n ∣ m) : x ^ m = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, hx, one_pow]

variable [GammaP p]

theorem aEnd_pow_gammaP : aEnd p ^ (p ^ gammaP p) = 1 :=
  pow_eq_one_of_dvd' (aEnd_pow p) (dvd_pow_self p (gammaP_pos p).ne')

variable [Fact (p ≠ 2)]

/-- `(i, j, k) ↦ a^i s^j t^k`, as endomorphisms of `Ã`. -/
def actEnd : C p →* Module.End (ZMod p)[X] (At p) where
  toFun c := aEnd p ^ (Multiplicative.toAdd c).1.val * sEnd p ^ (Multiplicative.toAdd c).2.1.val *
    tEnd p ^ (Multiplicative.toAdd c).2.2.val
  map_one' := by simp
  map_mul' c d := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    rw [pow_val_add (aEnd_pow_gammaP p), pow_val_add (sEnd_pow p), pow_val_add (tEnd_pow p)]
    generalize (Multiplicative.toAdd c).1.val = i
    generalize (Multiplicative.toAdd d).1.val = i'
    generalize (Multiplicative.toAdd c).2.1.val = j
    generalize (Multiplicative.toAdd d).2.1.val = j'
    generalize (Multiplicative.toAdd c).2.2.val = k
    generalize (Multiplicative.toAdd d).2.2.val = k'
    have h1 : Commute (aEnd p ^ i') (sEnd p ^ j) := (commute_aEnd_sEnd p).pow_pow _ _
    have h2 : Commute (aEnd p ^ i' * sEnd p ^ j') (tEnd p ^ k) := (commute_tEnd p _).pow_right _
    calc aEnd p ^ i * aEnd p ^ i' * (sEnd p ^ j * sEnd p ^ j') * (tEnd p ^ k * tEnd p ^ k')
        = aEnd p ^ i * (aEnd p ^ i' * sEnd p ^ j) * sEnd p ^ j' * tEnd p ^ k * tEnd p ^ k' := by
          simp only [mul_assoc]
      _ = aEnd p ^ i * sEnd p ^ j * ((aEnd p ^ i' * sEnd p ^ j') * tEnd p ^ k) *
            tEnd p ^ k' := by
          rw [h1.eq]; simp only [mul_assoc]
      _ = _ := by rw [h2.eq]; simp only [mul_assoc]

/-- The action of `C` on `Ã` (Construction 3.1), `c ↦ (α ↦ α^c)`. -/
def actP : C p →* MulAut (Multiplicative (At p)) where
  toFun c :=
    { toFun := fun x => Multiplicative.ofAdd (actEnd p c (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd (actEnd p c⁻¹ (Multiplicative.toAdd x))
      left_inv := fun x => by
        change Multiplicative.ofAdd ((actEnd p c⁻¹ * actEnd p c) (Multiplicative.toAdd x)) = x
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun x => by
        change Multiplicative.ofAdd ((actEnd p c * actEnd p c⁻¹) (Multiplicative.toAdd x)) = x
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      map_mul' := fun x y => by
        simp only [toAdd_mul, map_add, ofAdd_add] }
  map_one' := by
    refine MulEquiv.ext fun x => ?_
    change Multiplicative.ofAdd (actEnd p 1 (Multiplicative.toAdd x)) = x
    rw [map_one]; rfl
  map_mul' c d := by
    refine MulEquiv.ext fun x => ?_
    change Multiplicative.ofAdd (actEnd p (c * d) (Multiplicative.toAdd x)) =
      Multiplicative.ofAdd ((actEnd p c * actEnd p d) (Multiplicative.toAdd x))
    rw [map_mul]

/-- The group `P = Ã ⋊ C`. -/
abbrev P : Type := SemidirectProduct (Multiplicative (At p)) (C p) (actP p)

/-! ### Named elements -/

/-- An element of `Ã` viewed in `P`. -/
def ofA (α : At p) : P p := SemidirectProduct.inl (Multiplicative.ofAdd α)

/-- An element of `C` viewed in `P`. -/
def ofC (c : C p) : P p := SemidirectProduct.inr c

def a : P p := ofC p (Multiplicative.ofAdd (1, 0, 0))
def s : P p := ofC p (Multiplicative.ofAdd (0, 1, 0))
def t : P p := ofC p (Multiplicative.ofAdd (0, 0, 1))

def u : P p := ofA p (1, 0, 0)
def y : P p := ofA p (0, 1, 0)
def w : P p := ofA p (0, 0, 1)

/-- `v = T²w`. -/
noncomputable def v : P p := ofA p (0, 0, T p 3 ^ 2)
/-- `z₀ = T⁴u`. -/
noncomputable def z₀ : P p := ofA p (T p 5 ^ 4, 0, 0)
/-- `z₁ = Ty`. -/
noncomputable def z₁ : P p := ofA p (0, T p 2, 0)
/-- `m = T³u`. -/
noncomputable def m : P p := ofA p (T p 5 ^ 3, 0, 0)

/-- `Z = ⟨z₀, z₁⟩ ≅ C_p × C_p`. -/
noncomputable def Z : Subgroup (P p) := Subgroup.closure {z₀ p, z₁ p}

/-- The `p + 1` subgroups of order `p` of `Z`, indexed by `I = {0, ∞} ∪ 𝔽_p^×`, encoded as
`Option (ZMod p)` with `none = ∞`: `Z_0 = ⟨z₀⟩`, `Z_∞ = ⟨z₁⟩`, `Z_e = ⟨z₁ z₀^e⟩`. -/
noncomputable def Zi : Option (ZMod p) → Subgroup (P p)
  | none => Subgroup.zpowers (z₁ p)
  | some i => if i = 0 then Subgroup.zpowers (z₀ p) else Subgroup.zpowers (z₁ p * z₀ p ^ i.val)

/-- `n_0 = 0`, `n_∞ = y`, `n_e = y + e m` (written multiplicatively). -/
noncomputable def ni : Option (ZMod p) → P p
  | none => y p
  | some i => if i = 0 then 1 else y p * m p ^ i.val

/-- `t_i = n_i + v`. -/
noncomputable def ti (i : Option (ZMod p)) : P p := ni p i * v p

/-- `Ñ = R₅u ⊕ R₂y` and `N = Ñ⟨t^p⟩` (so `N = Ñ` for `p ≥ 5`, where `t^p = 1`). -/
noncomputable def N : Subgroup (P p) :=
  Subgroup.closure ((Set.range fun β : R p 5 × R p 2 => ofA p (β.1, β.2, 0)) ∪ {t p ^ p})

/-! ### Membership in `N` -/

theorem actP_apply (c : C p) (x : Multiplicative (At p)) :
    actP p c x = Multiplicative.ofAdd (actEnd p c (Multiplicative.toAdd x)) := rfl

/-- The `w`-component of an element of `Ã`. -/
def wc : Multiplicative (At p) →* Multiplicative (R p 3) where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).2.2
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fact (p ≠ 2)] in
theorem aEnd_pow_wc (i : ℕ) (x : At p) : ((aEnd p ^ i) x).2.2 = x.2.2 := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (aEnd p) n]
    change (aEnd p ((aEnd p ^ n) x)).2.2 = x.2.2
    rw [← ih]
    simp [aEnd, Dmap]

omit [Fact (p ≠ 2)] in
theorem sEnd_pow_wc (j : ℕ) (x : At p) :
    ((sEnd p ^ j) x).2.2 = (1 + X ^ 2 : (ZMod p)[X]) ^ j • x.2.2 := by
  obtain ⟨α, β, γ⟩ := x
  rw [sEnd_pow_apply]

/-- `C` acts on the `w`-component by a polynomial. -/
theorem wc_actEnd (c : C p) (x : At p) :
    (actEnd p c x).2.2 = ((1 + X ^ 2 : (ZMod p)[X]) ^ (Multiplicative.toAdd c).2.1.val *
      (1 + X) ^ (Multiplicative.toAdd c).2.2.val) • x.2.2 := by
  change ((aEnd p ^ _) ((sEnd p ^ _) ((tEnd p ^ _) x))).2.2 = _
  rw [aEnd_pow_wc, sEnd_pow_wc, tEnd_pow_apply, mul_smul]
  rfl

/-- The reduction `ZMod (p^τ) → ZMod p` (the exponent of `t` modulo `p`). -/
def redTau : ZMod (p ^ tauP p) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (tauP_pos p).ne') (ZMod p)

omit [Fact (p ≠ 2)] in
theorem dvd_val_of_redTau_eq_zero {k : ZMod (p ^ tauP p)} (hk : redTau p k = 0) : p ∣ k.val := by
  rw [redTau, ZMod.castHom_apply, ZMod.cast_eq_val] at hk
  exact (ZMod.natCast_eq_zero_iff _ _).1 hk

/-- The elements of `C` lying in `⟨t^p⟩`. -/
def CN : Subgroup (C p) where
  carrier := {c | (Multiplicative.toAdd c).1 = 0 ∧ (Multiplicative.toAdd c).2.1 = 0 ∧
    redTau p (Multiplicative.toAdd c).2.2 = 0}
  one_mem' := ⟨rfl, rfl, map_zero _⟩
  mul_mem' := fun {c d} hc hd => by
    refine ⟨?_, ?_, ?_⟩
    · change (Multiplicative.toAdd c).1 + (Multiplicative.toAdd d).1 = 0
      rw [hc.1, hd.1, add_zero]
    · change (Multiplicative.toAdd c).2.1 + (Multiplicative.toAdd d).2.1 = 0
      rw [hc.2.1, hd.2.1, add_zero]
    · change redTau p ((Multiplicative.toAdd c).2.2 + (Multiplicative.toAdd d).2.2) = 0
      rw [map_add, hc.2.2, hd.2.2, add_zero]
  inv_mem' := fun {c} hc => by
    refine ⟨?_, ?_, ?_⟩
    · change -(Multiplicative.toAdd c).1 = 0
      rw [hc.1, neg_zero]
    · change -(Multiplicative.toAdd c).2.1 = 0
      rw [hc.2.1, neg_zero]
    · change redTau p (-(Multiplicative.toAdd c).2.2) = 0
      rw [map_neg, hc.2.2, neg_zero]

/-- `(1 + T)^{pj}` acts trivially on `R₃`. -/
theorem one_add_X_pow_mul_smul_R3 (j : ℕ) (r : R p 3) :
    (1 + X : (ZMod p)[X]) ^ (p * j) • r = r := by
  have h3 := three_le_p p
  have hp' : (1 + X : (ZMod p)[X]) ^ p = 1 + X ^ p := by rw [add_pow_char, one_pow]
  have key : ∀ r : R p 3, (1 + X : (ZMod p)[X]) ^ p • r = r := fun r => by
    rw [hp', add_smul, one_smul, X_pow_smul_R p h3, add_zero]
  induction j with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add, mul_smul, key, ih]

/-- `⟨t^p⟩` acts trivially on the `w`-component. -/
theorem wc_actP_of_mem {c : C p} (hc : c ∈ CN p) (x : Multiplicative (At p)) :
    wc p (actP p c x) = wc p x := by
  change Multiplicative.ofAdd (actEnd p c (Multiplicative.toAdd x)).2.2 = _
  rw [wc_actEnd, hc.2.1]
  obtain ⟨j, hj⟩ := dvd_val_of_redTau_eq_zero p hc.2.2
  simp only [ZMod.val_zero, pow_zero, one_mul]
  rw [hj, one_add_X_pow_mul_smul_R3]
  rfl

/-- `C` preserves the elements with trivial `w`-component. -/
theorem wc_actP_eq_one (c : C p) {x : Multiplicative (At p)} (hx : wc p x = 1) :
    wc p (actP p c x) = 1 := by
  have hx' : (Multiplicative.toAdd x).2.2 = 0 := hx
  change Multiplicative.ofAdd (actEnd p c (Multiplicative.toAdd x)).2.2 = _
  rw [wc_actEnd, hx', smul_zero]; rfl

/-- `N`, described by components. -/
def N' : Subgroup (P p) where
  carrier := {x | wc p x.left = 1 ∧ x.right ∈ CN p}
  one_mem' := ⟨map_one _, one_mem _⟩
  mul_mem' := fun {x y} hx hy => by
    refine ⟨?_, mul_mem hx.2 hy.2⟩
    rw [SemidirectProduct.mul_left, map_mul, hx.1, wc_actP_eq_one _ _ hy.1, one_mul]
  inv_mem' := fun {x} hx => by
    refine ⟨?_, inv_mem hx.2⟩
    rw [SemidirectProduct.inv_left]
    exact wc_actP_eq_one _ _ (by rw [map_inv, hx.1, inv_one])

/-- The `C`-coordinate of `t^p`. -/
def cP : C p := Multiplicative.ofAdd (0, 0, (p : ZMod (p ^ tauP p)))

theorem t_pow_p : t p ^ p = ofC p (cP p) := by
  rw [t, ofC, ofC, ← map_pow, cP, ← ofAdd_nsmul]
  congr 2
  simp

omit [Fact (p ≠ 2)] in
theorem cP_mem : cP p ∈ CN p := by
  refine ⟨rfl, rfl, ?_⟩
  change redTau p (p : ZMod (p ^ tauP p)) = 0
  rw [map_natCast, ZMod.natCast_self]

theorem N_eq : N p = N' p := by
  apply le_antisymm
  · rw [N, Subgroup.closure_le]
    rintro x (⟨β, rfl⟩ | hx)
    · exact ⟨rfl, one_mem _⟩
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, t_pow_p]
      exact ⟨map_one _, cP_mem p⟩
  · intro x hx
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    refine mul_mem ?_ ?_
    · have h : (Multiplicative.toAdd x.left).2.2 = 0 := hx.1
      refine Subgroup.subset_closure (Or.inl
        ⟨((Multiplicative.toAdd x.left).1, (Multiplicative.toAdd x.left).2.1), ?_⟩)
      change ofA p (_, _, 0) = _
      rw [← h]; rfl
    · have ht : t p ^ p ∈ N p := Subgroup.subset_closure (Or.inr rfl)
      obtain ⟨h1, h2, h3⟩ := hx.2
      obtain ⟨j, hj⟩ := dvd_val_of_redTau_eq_zero p h3
      have hc : x.right = cP p ^ j := by
        rw [cP, ← ofAdd_nsmul]
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [h1]; simp
        · rw [h2]; simp
        · change (Multiplicative.toAdd x.right).2.2 = j • (p : ZMod (p ^ tauP p))
          rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x.right).2.2, hj, nsmul_eq_mul]
          push_cast; ring
      rw [hc]
      change ofC p (cP p ^ j) ∈ N p
      rw [ofC, map_pow]
      rw [t_pow_p] at ht
      exact pow_mem ht _

theorem mem_N {x : P p} : x ∈ N p ↔ wc p x.left = 1 ∧ x.right ∈ CN p := by
  rw [N_eq]; rfl

/-- Proposition 3.2(a), normality part. -/
instance N_normal : (N p).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [mem_N] at hn ⊢
  have hr : (g * n * g⁻¹).right = n.right := by
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  refine ⟨?_, hr ▸ hn.2⟩
  have hl : (g * n * g⁻¹).left =
      g.left * actP p g.right n.left * actP p n.right g.left⁻¹ := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left]
    have hc : g.right * n.right * g.right⁻¹ = n.right := by
      rw [mul_comm g.right, mul_inv_cancel_right]
    rw [← MulAut.mul_apply, ← map_mul (actP p), hc]
  rw [hl, map_mul, map_mul, wc_actP_eq_one _ _ hn.1, wc_actP_of_mem _ hn.2, map_inv, mul_one,
    mul_inv_cancel]

/-- `φ : P → 𝔽_p`, the exponent of `s`. -/
def phiP : P p →* Multiplicative (ZMod p) :=
  (AddMonoidHom.toMultiplicative
      ((AddMonoidHom.fst (ZMod p) (ZMod (p ^ tauP p))).comp
        (AddMonoidHom.snd (ZMod (p ^ gammaP p)) (ZMod p × ZMod (p ^ tauP p))))).comp
    SemidirectProduct.rightHom

/-- `S = ker φ = Ã⟨a, t⟩`. -/
def S : Subgroup (P p) := (phiP p).ker

/-- `P̄ = P/N`. -/
abbrev Pbar : Type := P p ⧸ N p

/-- `W₀ = R₃w̄ ⋊ ⟨s̄, t̄⟩ ≤ P̄`. -/
def W₀ : Subgroup (Pbar p) := Subgroup.closure {(w p : Pbar p), (s p : Pbar p), (t p : Pbar p)}

/-! ### The automorphism `σ` -/

theorem N_le_ker_phiP : N p ≤ (phiP p).ker := by
  intro x hx
  exact (mem_N p |>.mp hx).2.2.1

/-- `φ` on `P̄`. -/
def phiBar : Pbar p →* Multiplicative (ZMod p) := QuotientGroup.lift (N p) (phiP p) (N_le_ker_phiP p)

theorem wc_v (c : C p) : wc p (actP p c (v p).left) = wc p (v p).left := by
  have hv : (Multiplicative.toAdd (v p).left).2.2 = ((X : (ZMod p)[X]) ^ 2) • (1 : R p 3) :=
    T_pow_eq_smul p 3 2
  have fix : ∀ f : (ZMod p)[X], ∀ n : ℕ,
      (1 + X * f) ^ n • ((X : (ZMod p)[X]) ^ 2) • (1 : R p 3) = (X : (ZMod p)[X]) ^ 2 • 1 := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (1 + X * f) n, mul_smul, add_smul, one_smul, smul_smul (X * f),
        show X * f * X ^ 2 = f * X ^ 3 by ring, mul_smul, X_pow_smul_R p le_rfl, smul_zero,
        add_zero, ih]
  change Multiplicative.ofAdd (actEnd p c (Multiplicative.toAdd (v p).left)).2.2 =
    Multiplicative.ofAdd (Multiplicative.toAdd (v p).left).2.2
  rw [wc_actEnd, hv, mul_smul]
  have h1 := fix 1 (Multiplicative.toAdd c).2.2.val
  have h2 := fix X (Multiplicative.toAdd c).2.1.val
  rw [mul_one] at h1
  rw [← pow_two] at h2
  rw [h1, h2]

theorem vbar_central (x : Pbar p) : Commute (v p : Pbar p) x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine Eq.symm ?_
  change ((x * v p : P p) : Pbar p) = ((v p * x : P p) : Pbar p)
  rw [QuotientGroup.eq_iff_div_mem, mem_N]
  have hvr : (v p).right = 1 := rfl
  have hr : (x * v p / (v p * x)).right = 1 := by
    simp [div_eq_mul_inv, hvr]
  refine ⟨?_, hr ▸ one_mem _⟩
  have hl : (x * v p / (v p * x)).left =
      x.left * actP p x.right (v p).left * ((v p).left * x.left)⁻¹ := by
    simp [div_eq_mul_inv, hvr, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
  rw [hl, map_mul, map_mul, wc_v, map_inv, map_mul, mul_comm (wc p (v p).left), mul_inv_cancel]

omit [Fact (p ≠ 2)] in
theorem p_nsmul_At (x : At p) : p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)[X] p x]
  have : ((p : ℕ) : (ZMod p)[X]) = 0 := CharP.cast_eq_zero (ZMod p)[X] p
  rw [this, zero_smul]

theorem v_pow_p : v p ^ p = 1 := by
  rw [v, ofA, ← map_pow, ← ofAdd_nsmul, p_nsmul_At]; rfl

/-- `k ↦ v̄^k`. -/
def vPow : Multiplicative (ZMod p) →* Pbar p where
  toFun k := (v p : Pbar p) ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' k l := by
    have h : (v p : Pbar p) ^ p = 1 := by
      rw [← QuotientGroup.mk_pow, v_pow_p]; rfl
    exact pow_val_add h _ _

theorem phiBar_vPow (k : Multiplicative (ZMod p)) : phiBar p (vPow p k) = 1 := by
  have h : phiBar p (v p : Pbar p) = 1 := rfl
  change phiBar p ((v p : Pbar p) ^ _) = 1
  rw [map_pow, h, one_pow]

theorem vPow_comm (k : Multiplicative (ZMod p)) (x : Pbar p) : Commute (vPow p k) x :=
  (vbar_central p x).pow_left _

/-- The automorphism `σ(x) = x v̄^{φ(x)}` of `P̄` (Prop. 3.2(a)). -/
def sigmaBar : Pbar p ≃* Pbar p where
  toFun x := x * vPow p (phiBar p x)
  invFun x := x * vPow p (phiBar p x)⁻¹
  left_inv x := by
    simp only [map_mul, phiBar_vPow, mul_one, map_inv, mul_inv_cancel_right]
  right_inv x := by
    simp only [map_mul, map_inv, phiBar_vPow, inv_one, mul_one, inv_mul_cancel_right]
  map_mul' x y := by
    rw [map_mul, map_mul, mul_assoc x y, ← mul_assoc y, ← (vPow_comm p _ y).eq]
    simp only [mul_assoc]

theorem sigmaBar_spec (x : P p) :
    sigmaBar p (x : Pbar p) =
      ((x * v p ^ (Multiplicative.toAdd (phiP p x)).val : P p) : Pbar p) := rfl

/-! ### Orders -/

omit [Fact (p ≠ 2)] in
theorem card_R (k : ℕ) : Nat.card (R p k) = p ^ k := by
  have hm : ((X : (ZMod p)[X]) ^ k).Monic := monic_X_pow k
  let pb := AdjoinRoot.powerBasis' hm
  have hd : pb.dim = k := by
    simp [pb]
  have e : AdjoinRoot ((X : (ZMod p)[X]) ^ k) ≃ (Fin pb.dim → ZMod p) :=
    pb.basis.equivFun.toEquiv
  have h := Nat.card_congr e
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hd] at h
  exact h

omit [Fact (p ≠ 2)] in
theorem card_At : Nat.card (At p) = p ^ 10 := by
  rw [Nat.card_prod, Nat.card_prod, card_R, card_R, card_R, ← pow_add, ← pow_add]

omit hp [Fact (p ≠ 2)] in
theorem card_C : Nat.card (C p) = p ^ (1 + tauP p + gammaP p) := by
  change Nat.card (ZMod (p ^ gammaP p) × ZMod p × ZMod (p ^ tauP p)) = _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
  ring

/-- `|P| = p^(11 + e + γ)`. -/
theorem card_P : Nat.card (P p) = p ^ (11 + tauP p + gammaP p) := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, card_C]
  change Nat.card (At p) * _ = _
  rw [card_At, ← pow_add]
  ring_nf

end OddIso
