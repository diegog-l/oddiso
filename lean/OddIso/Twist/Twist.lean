module

public import OddIso.Twist.Approx
public import OddIso.Twist.Whitehead

@[expose] public section

/-!
# The twisting principle (Theorem 2.1 of the paper, case `j = 1`)

Let `G` be a group (finite in `Y_card` and `twist`), `p` an odd prime, `φ : G →* Multiplicative (ZMod p)`,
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

noncomputable section

namespace OddIso.Twist

open MonoidAlgebra Pointwise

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

variable {G : Type} [Group G] {p : ℕ} [hp : Fact p.Prime]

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

lemma one_le_p : 1 ≤ p := hp.out.one_lt.le

lemma κ_pow_mul : d.κ ^ (p - 1) * d.κ = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel one_le_p, d.κ_pow]

lemma mul_κ_pow : d.κ * d.κ ^ (p - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel one_le_p, d.κ_pow]

/-- `κ` as a unit (its inverse is `κ ^ (p - 1)`). -/
def κu : (MonoidAlgebra ℚ G)ˣ where
  val := d.κ
  inv := d.κ ^ (p - 1)
  val_inv := d.mul_κ_pow
  inv_val := d.κ_pow_mul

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

@[simp] lemma val_κu : (d.κu : 𝔸) = d.κ := rfl

@[simp] lemma val_κu_inv : (↑d.κu⁻¹ : 𝔸) = d.κ ^ (p - 1) := rfl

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
    exact Commute.smul_right (d.θ_comm g) r

/-- Every element of `ℤX₀` commutes with the `D_i`. -/
lemma D_comm_zspan (i : ZMod p) {x : 𝔸} (hx : x ∈ zspan (φ.ker : Set G)) :
    Commute (d.D i) x := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, rfl⟩ := ha
    exact d.D_comm i g hg
  | zero => exact Commute.zero_right _
  | add x y _ _ h1 h2 => exact h1.add_right h2
  | smul n x _ h => exact Commute.smul_right h n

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


lemma Winv_comm {x : 𝔸} (h : Commute (d.Wu : 𝔸) x) : Commute (↑d.Wu⁻¹ : 𝔸) x :=
  h.units_inv_left

/-- `W⁻¹ s W = θ^(p-1) s`. -/
lemma Winv_s_W : (↑d.Wu⁻¹ : 𝔸) * ι s * d.Wu = d.θ ^ (p - 1) * ι s := by
  have h1 : d.θ * ((↑d.Wu⁻¹ : 𝔸) * ι s * d.Wu) = ι s := by
    calc d.θ * ((↑d.Wu⁻¹ : 𝔸) * ι s * d.Wu) = ↑d.Wu⁻¹ * (d.θ * ι s * d.Wu) := by
          simp only [mul_assoc]; exact (d.θ_central _).left_comm _
      _ = ι s := by rw [← d.W_mul_s, Units.inv_mul_cancel_left]
  calc (↑d.Wu⁻¹ : 𝔸) * ι s * d.Wu = d.θ ^ (p - 1) * (d.θ * ((↑d.Wu⁻¹ : 𝔸) * ι s * d.Wu)) := by
        rw [← mul_assoc, d.θ_pow_mul, one_mul]
    _ = d.θ ^ (p - 1) * ι s := by rw [h1]

/-- `W⁻¹ s⁻¹ W = θ s⁻¹`. -/
lemma Winv_sinv_W : (↑d.Wu⁻¹ : 𝔸) * ι s⁻¹ * d.Wu = d.θ * ι s⁻¹ := by
  have hs1 : ι s⁻¹ * ι s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hs2 : ι s * ι s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h' : ι s⁻¹ * (d.Wu : 𝔸) = d.θ * (d.Wu * ι s⁻¹) := by
    calc ι s⁻¹ * (d.Wu : 𝔸) = ι s⁻¹ * ((d.Wu : 𝔸) * ι s) * ι s⁻¹ := by
          simp only [mul_assoc, hs2, mul_one]
      _ = ι s⁻¹ * (ι s * d.θ * d.Wu) * ι s⁻¹ := by rw [d.W_mul_s, (d.θ_central (ι s)).eq]
      _ = d.θ * (d.Wu * ι s⁻¹) := by
          simp only [mul_assoc]; rw [← mul_assoc (ι s⁻¹), hs1, one_mul]
  rw [mul_assoc, h', (d.θ_central _).left_comm, Units.inv_mul_cancel_left]

end TwistData

/-! ### The subrings `ℤX₀`, `ℤG`, `ℤY` -/

variable (φ : G →* Multiplicative (ZMod p))

/-- `ℤX₀ ⊆ ℚG` as a subring. -/
def ZX0 : Subring (MonoidAlgebra ℚ G) :=
  spanSubring ℤ (φ.ker.toSubmonoid.map (MonoidAlgebra.of ℚ G))

variable (G) in
/-- `ℤG ⊆ ℚG` as a subring. -/
def ZG : Subring (MonoidAlgebra ℚ G) := spanSubring ℤ (MonoidHom.mrange (MonoidAlgebra.of ℚ G))

lemma mem_ZX0 {x : MonoidAlgebra ℚ G} : x ∈ ZX0 φ ↔ x ∈ zspan (φ.ker : Set G) := Iff.rfl

lemma of_mem_ZG (g : G) : MonoidAlgebra.of ℚ G g ∈ ZG G :=
  mem_spanSubring.2 (Submodule.subset_span (MonoidHom.mem_mrange.2 ⟨g, rfl⟩))

lemma ZX0_le_ZG {x : MonoidAlgebra ℚ G} (hx : x ∈ ZX0 φ) : x ∈ ZG G :=
  span_subset_subring (S := ZG G) (by rintro _ ⟨g, -, rfl⟩; exact of_mem_ZG g) hx

/-- A subring containing all `g ∈ G` contains `ℤG`. -/
lemma ZG_subset {S : Subring (MonoidAlgebra ℚ G)} (h : ∀ g, MonoidAlgebra.of ℚ G g ∈ S)
    {x : MonoidAlgebra ℚ G} (hx : x ∈ ZG G) : x ∈ S :=
  span_subset_subring (T := (MonoidHom.mrange (MonoidAlgebra.of ℚ G) : Set _))
    (by rintro _ hy; obtain ⟨g, rfl⟩ := MonoidHom.mem_mrange.1 hy; exact h g)
    (mem_spanSubring.1 hx)

variable {φ}

/-- Every `g ∈ G` is `x s^i` with `x ∈ X₀`. -/
lemma decomp {s : G} (hs : φ s = Multiplicative.ofAdd 1) (g : G) :
    ∃ x ∈ φ.ker, ∃ i : ℕ, g = x * s ^ i := by
  refine ⟨g * (s ^ (Multiplicative.toAdd (φ g)).val)⁻¹, ?_, _, by group⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hs, ← ofAdd_nsmul, nsmul_one,
    ZMod.natCast_zmod_val, ofAdd_toAdd, mul_inv_cancel]

/-- A subring containing `X₀` and `s` contains all of `G`. -/
lemma of_mem_of_subring {s : G} (hs : φ s = Multiplicative.ofAdd 1)
    {S : Subring (MonoidAlgebra ℚ G)} (h1 : ∀ x ∈ φ.ker, MonoidAlgebra.of ℚ G x ∈ S)
    (h2 : MonoidAlgebra.of ℚ G s ∈ S) (g : G) : MonoidAlgebra.of ℚ G g ∈ S := by
  obtain ⟨x, hx, i, rfl⟩ := decomp hs g
  rw [map_mul, map_pow]
  exact S.mul_mem (h1 x hx) (S.pow_mem h2 i)

lemma φ_surjective {s : G} (hs : φ s = Multiplicative.ofAdd 1) : Function.Surjective φ := by
  intro a
  refine ⟨s ^ (Multiplicative.toAdd a).val, ?_⟩
  rw [map_pow, hs, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

lemma card_ker_mul {s : G} (hs : φ s = Multiplicative.ofAdd 1) :
    Nat.card φ.ker * p = Nat.card G := by
  rw [← Subgroup.card_mul_index φ.ker, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (φ_surjective hs), Subgroup.card_top,
    Nat.card_eq_fintype_card (α := Multiplicative (ZMod p)), Fintype.card_multiplicative,
    ZMod.card]

/-- Normal form in a group generated by a subgroup `N` and an element `t` with
`t⁻¹ N t ⊆ N` and `t ^ n ∈ N`. -/
lemma closure_normal_form {M : Type*} [Group M] (N : Subgroup M) (t : M) {n : ℕ} (hn : 0 < n)
    (hconj : ∀ x ∈ N, t⁻¹ * x * t ∈ N) (htn : t ^ n ∈ N) {y : M}
    (hy : y ∈ Subgroup.closure ((N : Set M) ∪ {t})) : ∃ i < n, ∃ x ∈ N, y = t ^ i * x := by
  have hconjk : ∀ k : ℕ, ∀ x ∈ N, (t ^ k)⁻¹ * x * t ^ k ∈ N := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have := hconj _ (ih x hx)
      rw [pow_succ, mul_inv_rev]
      simpa only [mul_assoc] using this
  let T : Submonoid M :=
    { carrier := {y | ∃ i : ℕ, ∃ x ∈ N, y = t ^ i * x}
      one_mem' := ⟨0, 1, N.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i, x, hx, rfl⟩ ⟨j, z, hz, rfl⟩
        refine ⟨i + j, (t ^ j)⁻¹ * x * t ^ j * z, N.mul_mem (hconjk j x hx) hz, ?_⟩
        rw [pow_add]
        group }
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have hsub : ((N : Set M) ∪ {t}) ∪ ((N : Set M) ∪ {t})⁻¹ ⊆ T := by
    have hN : ∀ x ∈ N, x ∈ T := fun x hx => ⟨0, x, hx, by simp⟩
    have ht : t ∈ T := ⟨1, 1, N.one_mem, by simp⟩
    have ht' : t⁻¹ ∈ T := ⟨m, (t ^ (0 + m + 1))⁻¹, N.inv_mem htn, by group⟩
    rintro z (hz | hz)
    · rcases hz with hz | hz
      · exact hN z hz
      · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact ht
    · rw [Set.mem_inv] at hz
      rcases hz with hz | hz
      · exact hN z (by simpa using N.inv_mem hz)
      · rw [Set.mem_singleton_iff] at hz; rw [← inv_inv z, hz]; exact ht'
  have hyT : y ∈ T := by
    have : y ∈ (Subgroup.closure ((N : Set M) ∪ {t})).toSubmonoid := hy
    rw [Subgroup.closure_toSubmonoid] at this
    exact Submonoid.closure_le.2 hsub this
  obtain ⟨i, x, hx, rfl⟩ := hyT
  refine ⟨i % (0 + m + 1), Nat.mod_lt _ hn, (t ^ (0 + m + 1)) ^ (i / (0 + m + 1)) * x,
    N.mul_mem (N.pow_mem htn _) hx, ?_⟩
  rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]

/-- `ℤG` spans `ℚG` over `ℚ`. -/
lemma ZG_span (x : MonoidAlgebra ℚ G) : ∃ m : ℕ, 0 < m ∧ m • x ∈ ZG G := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y hx hy =>
    obtain ⟨m, hm, hmx⟩ := hx
    obtain ⟨n, hn, hny⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have h1 : (m * n) • x = n • (m • x) := by rw [mul_comm, mul_smul]
    have h2 : (m * n) • y = m • (n • y) := by rw [mul_smul]
    rw [smul_add, h1, h2]
    exact add_mem (nsmul_mem hmx _) (nsmul_mem hny _)
  | single g r =>
    refine ⟨r.den, r.den_pos, ?_⟩
    have : r.den • MonoidAlgebra.single g r = r.num • MonoidAlgebra.of ℚ G g := by
      rw [MonoidAlgebra.of_apply, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
        MonoidAlgebra.smul_single', MonoidAlgebra.smul_single', mul_one, Rat.den_mul_eq_num]
    rw [this]
    exact zsmul_mem (of_mem_ZG g) _

namespace TwistData

variable {φ : G →* Multiplicative (ZMod p)} {s : G} (d : TwistData p φ s)

local notation "𝔸" => MonoidAlgebra ℚ G
local notation "ι" => MonoidAlgebra.of ℚ G

/-- `ℤY ⊆ ℚG` as a subring. -/
def ZY : Subring 𝔸 := spanSubring ℤ ((Y p d).toSubmonoid.map (Units.coeHom 𝔸))

lemma ofU_mem_Y {x : G} (hx : x ∈ φ.ker) : ofU x ∈ Y p d :=
  Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)

lemma ks_mem_Y : d.ks ∈ Y p d := Subgroup.subset_closure (Or.inr rfl)

lemma val_mem_ZY {y : 𝔸ˣ} (hy : y ∈ Y p d) : (y : 𝔸) ∈ ZY d :=
  Submodule.subset_span ⟨y, hy, rfl⟩

lemma ZX0_le_ZY {x : 𝔸} (hx : x ∈ ZX0 φ) : x ∈ ZY d :=
  span_subset_subring (S := ZY d)
    (by rintro _ ⟨g, hg, rfl⟩; exact d.val_mem_ZY (d.ofU_mem_Y hg)) hx

/-- A subring containing `X₀`, `κ s` and their inverses contains `ℤY`. -/
lemma ZY_subset {S : Subring 𝔸} (h1 : ∀ x ∈ φ.ker, ι x ∈ S ∧ ι x⁻¹ ∈ S)
    (h2 : (d.ks : 𝔸) ∈ S) (h3 : (↑d.ks⁻¹ : 𝔸) ∈ S) {x : 𝔸} (hx : x ∈ ZY d) : x ∈ S := by
  have hY : Y p d ≤ S.toSubmonoid.units := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (⟨g, hg, rfl⟩ | h)
    · exact ⟨(h1 g hg).1, by simpa using (h1 g hg).2⟩
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact ⟨h2, h3⟩
  refine span_subset_subring ?_ hx
  rintro _ ⟨y, hy, rfl⟩
  exact (hY hy).1

/-- `κ⁻¹ X₀ κ ⊆ X₀`, for units. -/
lemma κu_conj {x : G} (hx : x ∈ φ.ker) : ∃ y ∈ φ.ker, d.κu⁻¹ * ofU x * d.κu = ofU y := by
  obtain ⟨y, hy, hxy⟩ := d.κ_norm x hx
  refine ⟨y, hy, Units.ext ?_⟩
  simp only [Units.val_mul, val_κu_inv, val_ofU, val_κu]
  rw [mul_assoc, hxy, ← mul_assoc, d.κ_pow_mul, one_mul]

lemma κu_comm : Commute d.κu (ofU s) := Units.ext d.κ_comm

/-- `(κ s)^p = s^p`. -/
theorem ks_pow : d.ks ^ p = ofU s ^ p := by
  have h : d.κu ^ p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, val_κu, d.κ_pow]; rfl)
  rw [ks, d.κu_comm.mul_pow, h, one_mul]

include d in
lemma pow_mem_ker : s ^ p ∈ φ.ker := by
  rw [MonoidHom.mem_ker, map_pow, d.hs, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

/-- The subgroup `X₀` of `(ℚG)ˣ`. -/
def X0u : Subgroup 𝔸ˣ := φ.ker.map ofU

lemma ks_conj : ∀ x ∈ X0u (φ := φ), d.ks⁻¹ * x * d.ks ∈ X0u (φ := φ) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := d.κu_conj hx
  refine ⟨s⁻¹ * y * s, ?_, ?_⟩
  · rw [MonoidHom.mem_ker] at hy
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp [hy]
  · rw [map_mul, map_mul, map_inv, ← hxy, ks, mul_inv_rev]
    group

lemma Y_eq_closure : Y p d = Subgroup.closure ((X0u (φ := φ) : Set 𝔸ˣ) ∪ {d.ks}) := by
  rfl

/-- **Normal form**: `Y = {x (κ s)^i | x ∈ X₀, 0 ≤ i < p}`. -/
theorem mem_Y_iff {y : 𝔸ˣ} : y ∈ Y p d ↔ ∃ x ∈ φ.ker, ∃ i < p, y = ofU x * d.ks ^ i := by
  constructor
  · intro hy
    have hy' : y⁻¹ ∈ Y p d := (Y p d).inv_mem hy
    rw [Y_eq_closure] at hy'
    have hpN : d.ks ^ p ∈ X0u (φ := φ) := by
      rw [ks_pow, ← map_pow]; exact ⟨_, d.pow_mem_ker, rfl⟩
    obtain ⟨i, hi, _, ⟨x, hx, rfl⟩, hyx⟩ :=
      closure_normal_form (X0u (φ := φ)) d.ks hp.out.pos d.ks_conj hpN hy'
    rw [inv_eq_iff_eq_inv] at hyx
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · refine ⟨x⁻¹, inv_mem hx, 0, hp.out.pos, ?_⟩
      rw [hyx, h0]; simp
    · obtain ⟨z, hz, hzeq⟩ := hpN
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi.le
      refine ⟨x⁻¹ * z⁻¹, mul_mem (inv_mem hx) (inv_mem hz), k, by omega, ?_⟩
      rw [hyx, map_mul, map_inv, map_inv, hzeq,
        show d.ks ^ p = d.ks ^ i * d.ks ^ k by rw [← pow_add, ← hk]]
      group
  · rintro ⟨x, hx, i, -, rfl⟩
    exact mul_mem (d.ofU_mem_Y hx) (pow_mem d.ks_mem_Y i)

variable [Finite G] in
/-- `|Y| ≤ |G|`, and `Y` is finite. -/
lemma card_Y_le : Nat.card (Y p d) ≤ Nat.card G ∧ Finite (Y p d) := by
  let f : Fin p × φ.ker → Y p d := fun xi =>
    ⟨ofU (xi.2 : G) * d.ks ^ (xi.1 : ℕ), (d.mem_Y_iff).2 ⟨xi.2, xi.2.2, xi.1, xi.1.2, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, i, hi, rfl⟩ := (d.mem_Y_iff).1 hy
    exact ⟨(⟨i, hi⟩, ⟨x, hx⟩), rfl⟩
  refine ⟨?_, Finite.of_surjective f hf⟩
  calc Nat.card (Y p d) ≤ Nat.card (Fin p × φ.ker) := Nat.card_le_card_of_surjective f hf
    _ = Nat.card G := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin, mul_comm,
        card_ker_mul d.hs]

/-! ### `ℚY = ℚG`, linear independence of `Y` -/

/-- The inclusion `Y → ℚG`. -/
def incl : (Y p d) →* 𝔸 := (Units.coeHom 𝔸).comp (Y p d).subtype

lemma κ_mem_of_subring {S : Subring 𝔸} (hS : ∀ x ∈ φ.ker, ι x ∈ S)
    (hdiv : ∀ x : 𝔸, ∀ n : ℕ, p ^ n • x ∈ S → x ∈ S) : d.κ ∈ S := by
  obtain ⟨n, hn⟩ := d.κ_mem
  exact hdiv _ n (span_subset_subring (by rintro _ ⟨g, hg, rfl⟩; exact hS g hg) hn)

lemma span_Y_eq_top : ⊤ ≤ Submodule.span ℚ (Set.range (d.incl)) := by
  let SQ : Subring 𝔸 := spanSubring ℚ ((Y p d).toSubmonoid.map (Units.coeHom 𝔸))
  have hmem : ∀ y ∈ Y p d, (y : 𝔸) ∈ SQ := fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩
  have hX : ∀ x ∈ φ.ker, ι x ∈ SQ := fun x hx => hmem _ (d.ofU_mem_Y hx)
  have hκ : d.κ ∈ SQ := by
    refine d.κ_mem_of_subring hX fun x n hx => ?_
    have hp0 : ((p ^ n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero n hp.out.ne_zero
    have : x = ((p ^ n : ℕ) : ℚ)⁻¹ • (p ^ n • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hp0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hx
  have hs : ι s ∈ SQ := by
    have : ι s = d.κ ^ (p - 1) * (d.ks : 𝔸) := by
      rw [val_ks, ← mul_assoc, d.κ_pow_mul, one_mul]
    rw [this]
    exact SQ.mul_mem (SQ.pow_mem hκ _) (hmem _ d.ks_mem_Y)
  have hG := of_mem_of_subring d.hs hX hs
  have hsub : (SQ : Set 𝔸) ⊆ Submodule.span ℚ (Set.range d.incl) := by
    apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  rw [← (MonoidAlgebra.basis G ℚ).span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨g, rfl⟩
  rw [MonoidAlgebra.basis_apply, ← MonoidAlgebra.of_apply]
  exact hsub (hG g)

omit [Group G] in
lemma finrank_QG : Module.finrank ℚ 𝔸 = Nat.card G :=
  Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis G ℚ)

variable [Finite G] in
/-- `Y` is linearly independent over `ℚ`. -/
theorem incl_linearIndependent : LinearIndependent ℚ d.incl := by
  obtain ⟨hcard, hfin⟩ := d.card_Y_le
  have := Fintype.ofFinite (Y p d)
  refine linearIndependent_of_top_le_span_of_card_le_finrank d.span_Y_eq_top ?_
  rw [finrank_QG (G := G), ← Nat.card_eq_fintype_card]
  exact hcard

variable [Finite G] in
/-- `|Y| = |G|`. -/
theorem Y_card : Nat.card (Y p d) = Nat.card G := by
  obtain ⟨hcard, hfin⟩ := d.card_Y_le
  have := Fintype.ofFinite (Y p d)
  refine le_antisymm hcard ?_
  have h := finrank_range_le_card (R := ℚ) d.incl
  rw [← finrank_QG (G := G), Nat.card_eq_fintype_card]
  calc Module.finrank ℚ 𝔸 = Module.finrank ℚ (Submodule.span ℚ (Set.range d.incl)) := by
        rw [top_le_iff.1 d.span_Y_eq_top, finrank_top]
    _ ≤ Fintype.card (Y p d) := h

/-! ### Lemma 2.5 -/

lemma κ_mem_invP_ZG : d.κ ∈ invP p (ZG G : Set 𝔸) :=
  invP_mono (fun _ h => ZX0_le_ZG φ h) d.κ_mem

lemma κ_mem_invP_ZY : d.κ ∈ invP p (ZY d : Set 𝔸) :=
  invP_mono (fun _ h => d.ZX0_le_ZY h) d.κ_mem

/-- **Lemma 2.5 (a)**: `ℤY[1/p] = ℤG[1/p]`. -/
theorem invP_ZY (x : 𝔸) : x ∈ invP p (ZY d : Set 𝔸) ↔ x ∈ invP p (ZG G : Set 𝔸) := by
  constructor
  · -- `ℤY ⊆ ℤG[1/p]`
    have hsub : ∀ y ∈ ZY d, y ∈ invPSubring p (ZG G) := by
      intro y hy
      have hκ : d.κ ∈ invPSubring p (ZG G) := d.κ_mem_invP_ZG
      refine d.ZY_subset (S := invPSubring p (ZG G)) (fun x _ => ?_) ?_ ?_ hy
      · exact ⟨subset_invP (ZG G) (of_mem_ZG x), subset_invP (ZG G) (of_mem_ZG x⁻¹)⟩
      · rw [val_ks]
        exact mul_mem hκ (subset_invP (ZG G) (of_mem_ZG s))
      · rw [val_ks_inv]
        exact mul_mem (subset_invP (ZG G) (of_mem_ZG s⁻¹)) (pow_mem hκ _)
    rintro ⟨n, hn⟩
    exact mem_invP_of_pow_smul (hsub _ hn)
  · -- `ℤG ⊆ ℤY[1/p]`
    have hsub : ∀ y ∈ ZG G, y ∈ invPSubring p (ZY d) := by
      intro y hy
      have hκ : d.κ ∈ invPSubring p (ZY d) := d.κ_mem_invP_ZY
      refine ZG_subset (of_mem_of_subring d.hs (fun x hx => ?_) ?_) hy
      · exact subset_invP (ZY d) (d.val_mem_ZY (d.ofU_mem_Y hx))
      · have : ι s = d.κ ^ (p - 1) * (d.ks : 𝔸) := by
          rw [val_ks, ← mul_assoc, d.κ_pow_mul, one_mul]
        rw [this]
        exact mul_mem (pow_mem hκ _) (subset_invP (ZY d) (d.val_mem_ZY d.ks_mem_Y))
    rintro ⟨n, hn⟩
    exact mem_invP_of_pow_smul (hsub _ hn)

/-- **Lemma 2.5 (b)**, in the form `ℤY_(p) = W ℤG_(p) W⁻¹`: conjugation by `W` is the
automorphism `x ↦ θ^φ(x) x` of `ℚG`, and it maps `ℤ_(p)G` onto `ℤ_(p)Y`. -/
theorem locP_ZY (x : 𝔸) :
    x ∈ locP p (ZY d : Set 𝔸) ↔ (↑d.Wu⁻¹ : 𝔸) * x * d.Wu ∈ locP p (ZG G : Set 𝔸) := by
  have hX0G : ∀ y ∈ locP p (ZX0 φ : Set 𝔸), y ∈ locPSubring p (ZG G) :=
    fun y hy => locP_mono (fun _ h => ZX0_le_ZG φ h) hy
  have hX0Y : ∀ y ∈ locP p (ZX0 φ : Set 𝔸), y ∈ locPSubring p (ZY d) :=
    fun y hy => locP_mono (fun _ h => d.ZX0_le_ZY h) hy
  have hWκ : Commute (↑d.Wu⁻¹ : 𝔸) d.κ := d.Winv_comm d.W_comm_κ
  constructor
  · -- `W⁻¹ ℤY W ⊆ ℤ_(p) G`
    let S : Subring 𝔸 := (locPSubring p (ZG G)).comap (conjRingHom d.Wu⁻¹)
    have hconj : ∀ y : 𝔸, y ∈ S ↔ (↑d.Wu⁻¹ : 𝔸) * y * d.Wu ∈ locPSubring p (ZG G) := by
      intro y; simp [S]
    have hsub : ∀ y ∈ ZY d, y ∈ S := by
      intro y hy
      refine d.ZY_subset (fun g hg => ?_) ?_ ?_ hy
      · rw [hconj, hconj, (d.Winv_comm (d.W_comm_of hg)).eq, mul_assoc, Units.inv_mul, mul_one,
          (d.Winv_comm (d.W_comm_of (inv_mem hg))).eq, mul_assoc, Units.inv_mul, mul_one]
        exact ⟨subset_locP (ZG G) (of_mem_ZG g), subset_locP (ZG G) (of_mem_ZG g⁻¹)⟩
      · rw [hconj, val_ks]
        have : (↑d.Wu⁻¹ : 𝔸) * (d.κ * ι s) * d.Wu = d.κ * d.θ ^ (p - 1) * ι s := by
          calc (↑d.Wu⁻¹ : 𝔸) * (d.κ * ι s) * d.Wu =
                ((↑d.Wu⁻¹ : 𝔸) * d.κ * d.Wu) * ((↑d.Wu⁻¹ : 𝔸) * ι s * d.Wu) := by
                simp only [mul_assoc, Units.mul_inv_cancel_left]
            _ = d.κ * d.θ ^ (p - 1) * ι s := by
                rw [d.Winv_s_W, hWκ.eq, mul_assoc d.κ, Units.inv_mul, mul_one, mul_assoc]
        rw [this]
        exact mul_mem (hX0G _ d.κθ_mem) (subset_locP (ZG G) (of_mem_ZG s))
      · rw [hconj, val_ks_inv]
        have hWκ' : Commute (↑d.Wu⁻¹ : 𝔸) (d.κ ^ (p - 1)) := hWκ.pow_right _
        have : (↑d.Wu⁻¹ : 𝔸) * (ι s⁻¹ * d.κ ^ (p - 1)) * d.Wu =
            ι s⁻¹ * (d.θ * d.κ ^ (p - 1)) := by
          calc (↑d.Wu⁻¹ : 𝔸) * (ι s⁻¹ * d.κ ^ (p - 1)) * d.Wu =
                ((↑d.Wu⁻¹ : 𝔸) * ι s⁻¹ * d.Wu) * ((↑d.Wu⁻¹ : 𝔸) * d.κ ^ (p - 1) * d.Wu) := by
                simp only [mul_assoc, Units.mul_inv_cancel_left]
            _ = d.θ * ι s⁻¹ * d.κ ^ (p - 1) := by
                rw [d.Winv_sinv_W, hWκ'.eq, mul_assoc (d.κ ^ (p - 1)), Units.inv_mul, mul_one]
            _ = ι s⁻¹ * (d.θ * d.κ ^ (p - 1)) := by
                rw [(d.θ_central _).eq, mul_assoc]
        rw [this]
        exact mul_mem (subset_locP (ZG G) (of_mem_ZG s⁻¹)) (hX0G _ d.θκ_mem)
    rintro ⟨c, hc, hcx⟩
    have := (hconj _).1 (hsub _ hcx)
    simp only [mul_smul_comm, smul_mul_assoc] at this
    exact mem_locP_of_smul (M := (ZG G : Set 𝔸)) hc this
  · -- `W ℤG W⁻¹ ⊆ ℤ_(p) Y`
    let S : Subring 𝔸 := (locPSubring p (ZY d)).comap (conjRingHom d.Wu)
    have hconj : ∀ y : 𝔸, y ∈ S ↔ (d.Wu : 𝔸) * y * ↑d.Wu⁻¹ ∈ locPSubring p (ZY d) := by
      intro y; simp [S]
    have hsub : ∀ y ∈ ZG G, y ∈ S := by
      intro y hy
      refine ZG_subset (of_mem_of_subring d.hs (fun g hg => ?_) ?_) hy
      · rw [hconj, (d.W_comm_of hg).eq, Units.mul_inv_cancel_right]
        exact subset_locP (ZY d) (d.val_mem_ZY (d.ofU_mem_Y hg))
      · rw [hconj, d.W_mul_s, Units.mul_inv_cancel_right]
        have : d.θ * ι s = d.θ * d.κ ^ (p - 1) * (d.ks : 𝔸) := by
          rw [val_ks, mul_assoc, ← mul_assoc (d.κ ^ (p - 1)), d.κ_pow_mul, one_mul]
        rw [this]
        exact mul_mem (hX0Y _ d.θκ_mem) (subset_locP (ZY d) (d.val_mem_ZY d.ks_mem_Y))
    rintro ⟨c, hc, hcx⟩
    have := (hconj _).1 (hsub _ hcx)
    simp only [mul_smul_comm, smul_mul_assoc] at this
    have hx : (d.Wu : 𝔸) * ((↑d.Wu⁻¹ : 𝔸) * x * d.Wu) * ↑d.Wu⁻¹ = x := by
      simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
    rw [hx] at this
    exact mem_locP_of_smul (M := (ZY d : Set 𝔸)) hc this

/-! ### Theorem 2.1 -/

/-- **Theorem 2.1** (`j = 1`): `ℤY = a ℤG a⁻¹` for a unit `a` of `ℚG` with
`a, a⁻¹ ∈ ℤ[1/p]G`. -/
theorem exists_conj (hp2 : p ≠ 2) :
    ∃ a : 𝔸ˣ, (a : 𝔸) ∈ invP p (ZG G : Set 𝔸) ∧ (↑a⁻¹ : 𝔸) ∈ invP p (ZG G : Set 𝔸) ∧
      ∀ x, x ∈ ZY d ↔ (↑a⁻¹ : 𝔸) * x * a ∈ ZG G := by
  obtain ⟨l, hl, hW⟩ := Wel_isElemProd hp2 d.θ_central d.θ_pow d.D_mul d.D_shift'
  exact approx (ZG G) (ZY d).toAddSubgroup ZG_span d.Wu l hl hW d.invP_ZY d.locP_ZY

/-- The ring map `ℤ[H] → ℚG` induced by `f : H →* ℚG` has image the `ℤ`-span of `f(H)`. -/
lemma mem_range_lift {H : Type*} [Monoid H] (f : H →* 𝔸) (x : 𝔸) :
    x ∈ (MonoidAlgebra.lift ℤ 𝔸 H f).toRingHom.range ↔
      x ∈ Submodule.span ℤ (Set.range f) := by
  constructor
  · rintro ⟨y, rfl⟩
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
    | single h n =>
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single]
      exact Submodule.smul_mem _ n (Submodule.subset_span ⟨h, rfl⟩)
  · intro hx
    refine span_subset_subring (S := (MonoidAlgebra.lift ℤ 𝔸 H f).toRingHom.range) ?_ hx
    rintro _ ⟨h, rfl⟩
    exact ⟨MonoidAlgebra.of ℤ H h, by simp⟩

variable [Finite G] in
/-- **Theorem 2.1** (`j = 1`): `ℤG ≅ ℤY` as rings. -/
theorem twist (hp2 : p ≠ 2) : Nonempty (MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ (Y p d)) := by
  obtain ⟨a, -, -, ha⟩ := d.exists_conj hp2
  let f₀ : MonoidAlgebra ℤ G →+* 𝔸 := (MonoidAlgebra.lift ℤ 𝔸 G (MonoidAlgebra.of ℚ G)).toRingHom
  let f₁ : MonoidAlgebra ℤ G →+* 𝔸 := (conjRingHom a).comp f₀
  let f₂ : MonoidAlgebra ℤ (Y p d) →+* 𝔸 := (MonoidAlgebra.lift ℤ 𝔸 (Y p d) d.incl).toRingHom
  have hli : LinearIndependent ℚ (MonoidAlgebra.of ℚ G) := by
    convert (MonoidAlgebra.basis G ℚ).linearIndependent using 1
    ext g
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]
  have hf₀ : Function.Injective f₀ := lift_injective _ hli
  have hf₁ : Function.Injective f₁ := by
    intro x y h
    apply hf₀
    have h' : (↑a⁻¹ : 𝔸) * f₁ x * a = ↑a⁻¹ * f₁ y * a := by rw [h]
    simpa [f₁, mul_assoc] using h'
  have hf₂ : Function.Injective f₂ := lift_injective _ d.incl_linearIndependent
  have hr₀ : ∀ x, x ∈ f₀.range ↔ x ∈ ZG G := fun x => by
    rw [mem_range_lift]; rfl
  have hr₂ : ∀ x, x ∈ f₂.range ↔ x ∈ ZY d := by
    intro x
    rw [mem_range_lift]
    have : Set.range d.incl = ((Y p d).toSubmonoid.map (Units.coeHom 𝔸) : Set 𝔸) := by
      ext z
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
    rw [this]; rfl
  have hrange : f₁.range = f₂.range := by
    ext x
    rw [hr₂, ha]
    constructor
    · rintro ⟨y, rfl⟩
      have : (↑a⁻¹ : 𝔸) * f₁ y * a = f₀ y := by simp [f₁, mul_assoc]
      rw [this]
      exact (hr₀ _).1 ⟨y, rfl⟩
    · intro hx
      obtain ⟨y, hy⟩ := (hr₀ _).2 hx
      refine ⟨y, ?_⟩
      simp only [f₁, RingHom.comp_apply, conjRingHom_apply, hy]
      simp [mul_assoc]
  exact ⟨(RingEquiv.ofBijective f₁.rangeRestrict
      ⟨fun x y h => hf₁ (congrArg Subtype.val h), f₁.rangeRestrict_surjective⟩).trans
    ((RingEquiv.subringCongr hrange).trans
      (RingEquiv.ofBijective f₂.rangeRestrict
        ⟨fun x y h => hf₂ (congrArg Subtype.val h), f₂.rangeRestrict_surjective⟩).symm)⟩

end TwistData

end OddIso.Twist
