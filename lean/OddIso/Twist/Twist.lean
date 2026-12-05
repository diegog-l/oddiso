module

public import OddIso.Twist.Approx
public import OddIso.Twist.Whitehead

@[expose] public section

/-!
# The twisting principle (Theorem 2.1 of the paper, case `j = 1`)

Let `G` be a finite group, `p` an odd prime, `φ : G →* Multiplicative (ZMod p)`,
`X₀ = ker φ`, and `s ∈ G` with `φ s = 1`. Work in `A = ℚG = MonoidAlgebra ℚ G`.
For `S ⊆ G`, `zspan S` is the `ℤ`-span of `S` in `A`; `invP p M` (`= M[1/p]`) and `locP p M`
(`= M_(p)`) are as in `OddIso.Twist.Approx`.

The data `(κ, θ, D)` of the paper's (T1)–(T3) form a `TwistData p φ s`. The group
`Y p d = ⟨X₀, κ s⟩ ≤ Aˣ` is `Subgroup.closure (ofU '' X₀ ∪ {κ s})`.

Main results:
* `TwistData.Y_card`: `Nat.card (Y p d) = Nat.card G`;
* `TwistData.mem_Y_iff`: `Y = {x (κ s)^i | x ∈ X₀, 0 ≤ i < p}`;
* `TwistData.ks_pow`: `(κ s)^p = s^p`;
* `TwistData.invP_ZY`, `TwistData.locP_ZY` (Lemma 2.5): `ℤY[1/p] = ℤG[1/p]` and
  `ℤY_(p) = W ℤG_(p) W⁻¹`, where `W` is the element of Lemma 2.4 (conjugation by `W` is the
  automorphism `φ₁ : x ↦ θ^φ(x) x` of the paper);
* `TwistData.exists_conj` (Theorem 2.1): `ℤY = a ℤG a⁻¹` for a unit `a` with `a, a⁻¹ ∈ ℤG[1/p]`;
* `TwistData.twist`: `ℤ[G] ≃+* ℤ[Y p d]`.

Differences with the paper: only `j = 1` is treated, and Lemma 2.5(b) is proved directly in the
form `ℤY_(p) = W ℤG_(p) W⁻¹` (checking generators), without the elements `u_j`. The linear
independence of `Y` is obtained over `ℚ` from `|Y| ≤ |G|` and `ℚY = ℚG`.
-/

namespace OddIso.Twist

open MonoidAlgebra

/-! ### Generalities -/

section General

variable {A : Type*} [Ring A]

/-- The `R`-span of a multiplicatively closed set `T` is closed under multiplication. -/
lemma span_mul_mem (R : Type*) [CommRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (T : Submonoid A) {x y : A}
    (hx : x ∈ Submodule.span R (T : Set A)) (hy : y ∈ Submodule.span R (T : Set A)) :
    x * y ∈ Submodule.span R (T : Set A) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span (T.mul_mem ha hb)
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul n y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ n h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul n x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n h

/-- The `R`-span of a submonoid, as a subring. -/
def spanSubring (R : Type*) [CommRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (T : Submonoid A) : Subring A where
  carrier := Submodule.span R (T : Set A)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  neg_mem' := Submodule.neg_mem _
  one_mem' := Submodule.subset_span T.one_mem
  mul_mem' := span_mul_mem R T

lemma mem_spanSubring {R : Type*} [CommRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] {T : Submonoid A} {x : A} :
    x ∈ spanSubring R T ↔ x ∈ Submodule.span R (T : Set A) := Iff.rfl

/-- A `ℤ`-span is contained in any subring containing the generators. -/
lemma span_subset_subring {S : Subring A} {T : Set A} (h : T ⊆ S) {x : A}
    (hx : x ∈ Submodule.span ℤ T) : x ∈ S := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact h ha
  | zero => exact S.zero_mem
  | add x y _ _ h1 h2 => exact S.add_mem h1 h2
  | smul n x _ h => exact zsmul_mem h n

/-- Conjugation `x ↦ a x a⁻¹` as a ring homomorphism. -/
def conjRingHom (a : Aˣ) : A →+* A where
  toFun x := a * x * ↑a⁻¹
  map_one' := by simp
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]

@[simp] lemma conjRingHom_apply (a : Aˣ) (x : A) : conjRingHom a x = a * x * ↑a⁻¹ := rfl

/-- The `ℤ`-algebra map `ℤ[H] → A` induced by `f : H →* A` is injective if `f` is linearly
independent over `ℚ`. -/
lemma lift_injective [Algebra ℚ A] {H : Type*} [Monoid H] (f : H →* A)
    (hf : LinearIndependent ℚ f) : Function.Injective (MonoidAlgebra.lift ℤ A H f) := by
  have hfZ : LinearIndependent ℤ f := hf.restrict_scalars' ℤ
  intro x y hxy
  have key : ∀ z : MonoidAlgebra ℤ H,
      MonoidAlgebra.lift ℤ A H f z = Finsupp.linearCombination ℤ f z.coeff := by
    intro z
    rw [MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]
  rw [key, key] at hxy
  exact MonoidAlgebra.coeff_injective (hfZ hxy)

end General

/-! ### The setting -/

variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- The `ℤ`-span of (the image of) a set `S ⊆ G` in `ℚG`. -/
def zspan (S : Set G) : Submodule ℤ (MonoidAlgebra ℚ G) :=
  Submodule.span ℤ (MonoidAlgebra.of ℚ G '' S)

/-- `g ↦ g` as a homomorphism `G →* (ℚG)ˣ`. -/
abbrev ofU : G →* (MonoidAlgebra ℚ G)ˣ := (MonoidAlgebra.of ℚ G).toHomUnits

@[simp] lemma val_ofU (g : G) : ((ofU g : (MonoidAlgebra ℚ G)ˣ) : MonoidAlgebra ℚ G) =
    MonoidAlgebra.of ℚ G g := rfl

@[simp] lemma val_ofU_inv (g : G) : ((ofU g)⁻¹ : (MonoidAlgebra ℚ G)ˣ).val =
    MonoidAlgebra.of ℚ G g⁻¹ := by
  rw [← map_inv]; rfl

variable (p) in
/-- The data (T1)–(T3) of Theorem 2.1 of the paper, for `φ : G → 𝔽_p` and `s ∈ G`.
* (T1) `κ ∈ ℤ[1/p] X₀`, `κ ^ p = 1`, `κ s = s κ`, `κ⁻¹ X₀ κ ⊆ X₀` (`X₀ = ker φ`);
* (T2) `θ` central, `θ ^ p = 1`, `θ κ⁻¹ = θ κ^(p-1)` and its inverse `κ θ^(p-1)` in `ℤ_(p) X₀`;
* (T3) `D_i` (`i : ZMod p`) pairwise orthogonal idempotents commuting with `X₀`, with
  `s⁻¹ D_i s = D_(i+1)` and `θ (1 - Σ D_i) = 1 - Σ D_i`. -/
structure TwistData (φ : G →* Multiplicative (ZMod p)) (s : G) where
  /-- The unit `κ` of (T1). -/
  κ : MonoidAlgebra ℚ G
  /-- The central unit `θ` of (T2). -/
  θ : MonoidAlgebra ℚ G
  /-- The idempotents `D_i` of (T3). -/
  D : ZMod p → MonoidAlgebra ℚ G
  hs : φ s = Multiplicative.ofAdd 1
  κ_mem : κ ∈ invP p (zspan (φ.ker : Set G) : Set (MonoidAlgebra ℚ G))
  κ_pow : κ ^ p = 1
  κ_comm : κ * MonoidAlgebra.of ℚ G s = MonoidAlgebra.of ℚ G s * κ
  κ_norm : ∀ x ∈ φ.ker, ∃ y ∈ φ.ker,
    MonoidAlgebra.of ℚ G x * κ = κ * MonoidAlgebra.of ℚ G y
  θ_comm : ∀ g : G, θ * MonoidAlgebra.of ℚ G g = MonoidAlgebra.of ℚ G g * θ
  θ_pow : θ ^ p = 1
  θκ_mem : θ * κ ^ (p - 1) ∈ locP p (zspan (φ.ker : Set G) : Set (MonoidAlgebra ℚ G))
  κθ_mem : κ * θ ^ (p - 1) ∈ locP p (zspan (φ.ker : Set G) : Set (MonoidAlgebra ℚ G))
  D_mul : ∀ i j, D i * D j = if i = j then D i else 0
  D_comm : ∀ i, ∀ x ∈ φ.ker, D i * MonoidAlgebra.of ℚ G x = MonoidAlgebra.of ℚ G x * D i
  D_shift : ∀ i, MonoidAlgebra.of ℚ G s⁻¹ * D i * MonoidAlgebra.of ℚ G s = D (i + 1)
  θ_D : θ * (1 - ∑ i, D i) = 1 - ∑ i, D i

namespace TwistData

variable {φ : G →* Multiplicative (ZMod p)} {s : G} (d : TwistData p φ s)

/-- `κ` as a unit (its inverse is `κ ^ (p - 1)`). -/
def κu : (MonoidAlgebra ℚ G)ˣ := Units.ofPowEqOne d.κ p d.κ_pow hp.out.ne_zero

/-- The unit `κ s`. -/
def ks : (MonoidAlgebra ℚ G)ˣ := d.κu * ofU s

end TwistData

variable (p) in
/-- The group `Y = X₀ ⟨κ s⟩ ≤ (ℚG)ˣ`. -/
def Y {φ : G →* Multiplicative (ZMod p)} {s : G} (d : TwistData p φ s) :
    Subgroup (MonoidAlgebra ℚ G)ˣ :=
  Subgroup.closure ((ofU '' (φ.ker : Set G)) ∪ {d.ks})

namespace TwistData

variable {φ : G →* Multiplicative (ZMod p)} {s : G} (d : TwistData p φ s)

local notation "𝔸" => MonoidAlgebra ℚ G
local notation "ι" => MonoidAlgebra.of ℚ G

/-! ### Basic facts about `κ`, `θ`, `D` -/

lemma one_le_p : 1 ≤ p := hp.out.one_lt.le

@[simp] lemma val_κu : (d.κu : 𝔸) = d.κ := rfl

lemma κ_pow_mul : d.κ ^ (p - 1) * d.κ = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel one_le_p, d.κ_pow]

lemma mul_κ_pow : d.κ * d.κ ^ (p - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel one_le_p, d.κ_pow]

@[simp] lemma val_κu_inv : (↑d.κu⁻¹ : 𝔸) = d.κ ^ (p - 1) :=
  Units.inv_eq_of_mul_eq_one_right d.mul_κ_pow

lemma θ_pow_mul : d.θ ^ (p - 1) * d.θ = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel one_le_p, d.θ_pow]

lemma mul_θ_pow : d.θ * d.θ ^ (p - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel one_le_p, d.θ_pow]

@[simp] lemma val_ks : (d.ks : 𝔸) = d.κ * ι s := rfl

lemma val_ks_inv : (↑d.ks⁻¹ : 𝔸) = ι s⁻¹ * d.κ ^ (p - 1) := by
  simp [ks, mul_inv_rev]

/-- `θ` is central in `ℚG`. -/
lemma θ_central (x : 𝔸) : Commute d.θ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add x y hx hy => exact hx.add_right hy
  | single g r =>
    have : MonoidAlgebra.single g r = r • ι g := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
    rw [this]
    exact (d.θ_comm g).smul_right r

/-- Every element of `ℤX₀` commutes with the `D_i`. -/
lemma D_comm_zspan (i : ZMod p) {x : 𝔸} (hx : x ∈ zspan (φ.ker : Set G)) :
    Commute (d.D i) x := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, rfl⟩ := ha
    exact d.D_comm i g hg
  | zero => exact Commute.zero_right _
  | add x y _ _ h1 h2 => exact h1.add_right h2
  | smul n x _ h => exact h.zsmul_right n

/-- `κ` commutes with the `D_i`. -/
lemma D_comm_κ (i : ZMod p) : Commute (d.D i) d.κ := by
  obtain ⟨n, hn⟩ := d.κ_mem
  have h := d.D_comm_zspan i hn
  have hp0 : ((p ^ n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero n hp.out.ne_zero
  have : d.κ = ((p ^ n : ℕ) : ℚ)⁻¹ • (p ^ n • d.κ) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hp0, one_smul]
  rw [this]
  exact h.smul_right _

/-! ### The element `W` -/

lemma D_shift' (i : ZMod p) : (↑(ofU s)⁻¹ : 𝔸) * d.D i * ↑(ofU s) = d.D (i + 1) := by
  rw [val_ofU_inv, val_ofU]; exact d.D_shift i

/-- The unit `W = 1 + Σ (θ^(-i) - 1) D_i` of Lemma 2.4. -/
def Wu : 𝔸ˣ where
  val := Wel d.θ d.D
  inv := Winv d.θ d.D
  val_inv := Wel_mul_Winv d.θ_central d.θ_pow d.D_mul
  inv_val := Winv_mul_Wel d.θ_central d.θ_pow d.D_mul

lemma W_comm_of {x : G} (hx : x ∈ φ.ker) : Commute (d.Wu : 𝔸) (ι x) :=
  Wel_commute d.θ_central fun i => d.D_comm i x hx

lemma W_comm_κ : Commute (d.Wu : 𝔸) d.κ :=
  Wel_commute d.θ_central fun i => d.D_comm_κ i

lemma W_mul_s : (d.Wu : 𝔸) * ι s = d.θ * ι s * d.Wu :=
  Wel_mul_s d.θ_central d.θ_pow d.D_shift' d.θ_D

