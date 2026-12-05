module

public import Mathlib

@[expose] public section

/-!
# Twists by central units are elementary (Lemma 2.4 of the paper)

Let `A` be a ring, `p` an odd prime, `s ∈ Aˣ`, `θ ∈ A` central with `θ ^ p = 1`, and
`D : ZMod p → A` pairwise orthogonal idempotents with `s⁻¹ D_i s = D_(i+1)` and `θ D' = D'` for
`D' = 1 - Σ D_i`. Put (`Wel`)
`W = D' + Σ θ^(-i) D_i = 1 + Σ (θ^(-i) - 1) D_i`
(exponents `i : ZMod p` are taken as `i.val`; this is harmless since `θ ^ p = 1`). Then
* `W` is a unit, with inverse `1 + Σ (θ^i - 1) D_i` (`Wel_mul_Winv`, `Winv_mul_Wel`);
* `W s = θ s W` (`Wel_mul_s`);
* `W` commutes with every element that commutes with all `D_i` (`Wel_commute`);
* `W` is a product of elementary units `1 + n`, `n ^ 2 = 0` (`Wel_isElemProd`).

For the last point we follow the paper: with matrix units `e_{i0} = s^(-i) D_0`,
`e_{0i} = D_0 s^i`, the element
`h_i(c) = x_{i0}(c) x_{0i}(-c⁻¹) x_{i0}(c) x_{i0}(-1) x_{0i}(1) x_{i0}(-1)` equals
`1 + (c - 1) D_i + (c⁻¹ - 1) D_0` (`two_by_two`, a computation with a `2 × 2` matrix unit system
over the commutative ring `Subring.center A`), and `W = Π_{i ≠ 0} h_i(θ^(-i))` because
`Σ_{i ≠ 0} i = 0` in `ZMod p` for odd `p`. The "diagonal" elements `1 + Σ (λ_i - 1) D_i` with
`λ_i` powers of `θ` multiply coordinatewise (`diagT_mul`).
-/

namespace OddIso.Twist

/-! ### Products of elementary units -/

section Elem

variable {A : Type*} [Ring A]

/-- `x` is a product of elementary units `1 + n` with `n * n = 0`. -/
def IsElemProd (x : A) : Prop :=
  ∃ l : List A, (∀ n ∈ l, n * n = 0) ∧ x = (l.map (1 + ·)).prod

lemma isElemProd_one : IsElemProd (1 : A) := ⟨[], by simp, by simp⟩

lemma isElemProd_elem {n : A} (hn : n * n = 0) : IsElemProd (1 + n) :=
  ⟨[n], by simpa using hn, by simp⟩

lemma IsElemProd.mul {x y : A} (hx : IsElemProd x) (hy : IsElemProd y) : IsElemProd (x * y) := by
  obtain ⟨l₁, h₁, rfl⟩ := hx
  obtain ⟨l₂, h₂, rfl⟩ := hy
  exact ⟨l₁ ++ l₂, fun n hn => (List.mem_append.1 hn).elim (h₁ n) (h₂ n), by simp⟩

lemma isElemProd_list_prod {L : List A} (h : ∀ x ∈ L, IsElemProd x) : IsElemProd L.prod := by
  induction L with
  | nil => simpa using isElemProd_one
  | cons x L ih =>
    rw [List.prod_cons]
    exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem x hy))

end Elem

/-! ### A `2 × 2` computation -/

section TwoByTwo

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- `x(c) y(-c') x(c) = u + c E - c' F` with `u = 1 - EF - FE`, for a `2 × 2` matrix unit
system `E = e₁₂`, `F = e₂₁` and `c c' = 1`. -/
lemma w_eq {E F : A} (hEE : E * E = 0) (hEFE : E * F * E = E) {c c' : R} (hc : c * c' = 1) :
    (1 + c • E) * (1 + (-c') • F) * (1 + c • E) = (1 - E * F - F * E) + c • E - c' • F := by
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hEE, hEFE, smul_zero,
    add_zero]
  match_scalars <;>
    first
    | linear_combination (0 : R) * hc
    | linear_combination (-c) * hc
    | linear_combination -hc

/-- The `2 × 2` identity `h(c) = 1 + (c - 1) EF + (c' - 1) FE`. -/
lemma two_by_two {E F : A} (hEE : E * E = 0) (hFF : F * F = 0) (hEFE : E * F * E = E)
    (hFEF : F * E * F = F) {c c' : R} (hc : c * c' = 1) :
    (1 + c • E) * (1 + (-c') • F) * (1 + c • E) * ((1 + (-1 : R) • E) * (1 + (1 : R) • F) *
      (1 + (-1 : R) • E)) = 1 + (c - 1) • (E * F) + (c' - 1) • (F * E) := by
  have h1 := w_eq hEE hEFE hc
  have h2 := w_eq (c := (-1 : R)) (c' := -1) hEE hEFE (by ring)
  rw [neg_neg] at h2
  rw [h1, h2]
  set u := 1 - E * F - F * E with hu
  have huE : u * E = 0 := by
    rw [hu, sub_mul, sub_mul, one_mul, hEFE, mul_assoc F E E, hEE, mul_zero, sub_self, sub_zero]
  have hEu : E * u = 0 := by
    rw [hu, mul_sub, mul_sub, mul_one, ← mul_assoc, hEE, zero_mul, ← mul_assoc, hEFE, sub_zero,
      sub_self]
  have huF : u * F = 0 := by
    rw [hu, sub_mul, sub_mul, one_mul, mul_assoc E F F, hFF, mul_zero, hFEF, sub_zero, sub_self]
  have hFu : F * u = 0 := by
    rw [hu, mul_sub, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, hFEF, hFF, zero_mul, sub_self,
      sub_zero]
  have huu : u * u = u := by
    nth_rewrite 2 [hu]
    rw [mul_sub, mul_sub, mul_one, ← mul_assoc, huE, zero_mul, ← mul_assoc, huF, zero_mul,
      sub_zero, sub_zero]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, huE, hEu, huF, hFu, huu, hEE, hFF, smul_zero, add_zero, sub_zero, zero_add,
    zero_sub]
  rw [hu]
  match_scalars <;> ring1

end TwoByTwo

/-! ### Diagonal elements -/

section Diag

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → A)

/-- The "diagonal" element `1 + Σ (λ_i - 1) D_i`. -/
def diagE (lam : ι → A) : A := 1 + ∑ i, (lam i - 1) * D i

omit [DecidableEq ι] in
@[simp] lemma diagE_one : diagE D 1 = 1 := by simp [diagE]

variable {D}

lemma diagE_mul (hD : ∀ i j, D i * D j = if i = j then D i else 0) (lam mu : ι → A)
    (hmu : ∀ i j, Commute (mu j) (D i)) : diagE D lam * diagE D mu = diagE D (lam * mu) := by
  have hST : (∑ i, (lam i - 1) * D i) * (∑ j, (mu j - 1) * D j) =
      ∑ i, (lam i - 1) * (mu i - 1) * D i := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ j, (lam i - 1) * D i * ((mu j - 1) * D j) =
        if i = j then (lam i - 1) * (mu i - 1) * D i else 0 := by
      intro j
      have hc : D i * (mu j - 1) = (mu j - 1) * D i :=
        ((hmu i j).sub_left (Commute.one_left _)).eq.symm
      rw [mul_assoc, ← mul_assoc (D i), hc, mul_assoc, hD i j]
      split_ifs with h
      · subst h; rw [mul_assoc]
      · simp
    simp_rw [h]
    simp
  have hterm : ∀ i, ((lam * mu) i - 1) * D i =
      (mu i - 1) * D i + ((lam i - 1) * D i + (lam i - 1) * (mu i - 1) * D i) := by
    intro i
    simp only [Pi.mul_apply]
    noncomm_ring
  unfold diagE
  rw [add_mul, one_mul, mul_add, mul_one, hST]
  simp_rw [hterm, Finset.sum_add_distrib]
  abel

end Diag

/-! ### Lemma 2.4 -/

section Whitehead

variable {A : Type*} [Ring A] {p : ℕ} [hp : Fact p.Prime]

instance : NeZero p := ⟨hp.out.ne_zero⟩

lemma pow_val_add {θ : A} (hθ : θ ^ p = 1) (i j : ZMod p) :
    θ ^ (i + j).val = θ ^ i.val * θ ^ j.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hθ]

lemma pow_val_zero (θ : A) : θ ^ (0 : ZMod p).val = 1 := by simp

lemma pow_val_one (θ : A) : θ ^ (1 : ZMod p).val = θ := by
  rw [ZMod.val_one, pow_one]

variable (θ : A) (D : ZMod p → A)

/-- `diagT e = 1 + Σ (θ ^ (e i) - 1) D_i`. -/
def diagT (e : ZMod p → ZMod p) : A := diagE D (fun i => θ ^ (e i).val)

/-- The element `W = D' + Σ θ^(-i) D_i = 1 + Σ (θ^(-i) - 1) D_i` of Lemma 2.4. -/
def Wel : A := 1 + ∑ i : ZMod p, (θ ^ (-i).val - 1) * D i

/-- The inverse `1 + Σ (θ^i - 1) D_i` of `W`. -/
def Winv : A := 1 + ∑ i : ZMod p, (θ ^ i.val - 1) * D i

variable {θ D}

lemma Wel_eq_diagT : Wel θ D = diagT θ D (fun i => -i) := rfl

lemma Winv_eq_diagT : Winv θ D = diagT θ D (fun i => i) := rfl

lemma diagT_zero : diagT θ D 0 = 1 := by
  simp [diagT, diagE]

lemma diagT_mul (hθc : ∀ x, Commute θ x) (hθ : θ ^ p = 1)
    (hD : ∀ i j, D i * D j = if i = j then D i else 0) (e f : ZMod p → ZMod p) :
    diagT θ D e * diagT θ D f = diagT θ D (e + f) := by
  unfold diagT
  rw [diagE_mul hD _ _ (fun i j => (hθc (D i)).pow_left _)]
  congr 1
  ext i
  simp [pow_val_add hθ]

lemma diagT_list_prod (hθc : ∀ x, Commute θ x) (hθ : θ ^ p = 1)
    (hD : ∀ i j, D i * D j = if i = j then D i else 0) {κ : Type*} (L : List κ)
    (e : κ → ZMod p → ZMod p) :
    (L.map fun k => diagT θ D (e k)).prod = diagT θ D (L.map e).sum := by
  induction L with
  | nil => simp [diagT_zero]
  | cons k L ih => simp [ih, diagT_mul hθc hθ hD]

lemma Wel_mul_Winv (hθc : ∀ x, Commute θ x) (hθ : θ ^ p = 1)
    (hD : ∀ i j, D i * D j = if i = j then D i else 0) : Wel θ D * Winv θ D = 1 := by
  rw [Wel_eq_diagT, Winv_eq_diagT, diagT_mul hθc hθ hD]
  convert diagT_zero (θ := θ) (D := D)
  ext i; simp

lemma Winv_mul_Wel (hθc : ∀ x, Commute θ x) (hθ : θ ^ p = 1)
    (hD : ∀ i j, D i * D j = if i = j then D i else 0) : Winv θ D * Wel θ D = 1 := by
  rw [Wel_eq_diagT, Winv_eq_diagT, diagT_mul hθc hθ hD]
  convert diagT_zero (θ := θ) (D := D)
  ext i; simp

/-- `W` commutes with every element commuting with `θ` and all `D_i`. -/
lemma Wel_commute (hθc : ∀ x, Commute θ x) {y : A} (hy : ∀ i, Commute (D i) y) :
    Commute (Wel θ D) y := by
  unfold Wel
  refine (Commute.one_left y).add_left (Commute.sum_left _ _ _ fun i _ => ?_)
  exact (((hθc y).pow_left _).sub_left (Commute.one_left y)).mul_left (hy i)

/-- The shift `s^(-k) D_i s^k = D_(i+k)`. -/
lemma D_shift_pow {s : Aˣ} (hs : ∀ i, (↑s⁻¹ : A) * D i * s = D (i + 1)) (i : ZMod p) (k : ℕ) :
    (↑(s ^ k)⁻¹ : A) * D i * ↑(s ^ k) = D (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_inv_rev, Units.val_mul, Units.val_mul]
    calc (↑s⁻¹ : A) * ↑(s ^ k)⁻¹ * D i * (↑(s ^ k) * ↑s)
        = ↑s⁻¹ * (↑(s ^ k)⁻¹ * D i * ↑(s ^ k)) * ↑s := by simp only [mul_assoc]
      _ = D (i + ↑(k + 1)) := by rw [ih, hs]; push_cast; ring_nf

/-- **Lemma 2.4 (a)**: `W s = θ s W`, i.e. `W s W⁻¹ = θ s`. -/
lemma Wel_mul_s (hθc : ∀ x, Commute θ x) (hθ : θ ^ p = 1) {s : Aˣ}
    (hs : ∀ i, (↑s⁻¹ : A) * D i * s = D (i + 1)) (hθD : θ * (1 - ∑ i, D i) = 1 - ∑ i, D i) :
    Wel θ D * s = θ * s * Wel θ D := by
  -- `s⁻¹ W s = 1 + Σ (θ^(-i) - 1) D_(i+1)`
  have h1 : (↑s⁻¹ : A) * Wel θ D * s = 1 + ∑ i : ZMod p, (θ ^ (-i).val - 1) * D (i + 1) := by
    unfold Wel
    rw [mul_add, add_mul, mul_one, Units.inv_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (↑s⁻¹ : A) * (θ ^ (-i).val - 1) = (θ ^ (-i).val - 1) * ↑s⁻¹ :=
      (((hθc _).pow_left _).sub_left (Commute.one_left _)).eq.symm
    rw [← hs i, ← mul_assoc, hc]
    simp only [mul_assoc]
  have h2 : ∑ i : ZMod p, (θ ^ (-i).val - 1) * D (i + 1) =
      ∑ j : ZMod p, (θ ^ (-(j - 1)).val - 1) * D j := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
      (fun j => (θ ^ (-(j - 1)).val - 1) * D j))
    simp
  have key : ∀ j : ZMod p, (θ ^ (-(j - 1)).val - 1) * D j =
      θ * ((θ ^ (-j).val - 1) * D j) + (θ - 1) * D j := by
    intro j
    rw [show -(j - 1) = 1 + -j by ring, pow_val_add hθ, pow_val_one]
    noncomm_ring
  have h3 : (↑s⁻¹ : A) * Wel θ D * s = θ * Wel θ D := by
    rw [h1, h2]
    simp_rw [key]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold Wel
    rw [mul_sub, mul_one] at hθD
    rw [← sub_eq_zero]
    have : 1 + (θ * ∑ i : ZMod p, (θ ^ (-i).val - 1) * D i + (θ - 1) * ∑ i, D i) -
        θ * (1 + ∑ i : ZMod p, (θ ^ (-i).val - 1) * D i) =
        (1 - ∑ i, D i) - (θ - θ * ∑ i, D i) := by noncomm_ring
    rw [this, hθD, sub_self]
  calc Wel θ D * s = s * (↑s⁻¹ * Wel θ D * s) := by simp only [mul_assoc, Units.mul_inv_cancel_left]
    _ = θ * s * Wel θ D := by rw [h3, ← mul_assoc, (hθc _).eq]

/-- `Σ_{i ∈ ZMod p} i = 0` for an odd prime `p`. -/
lemma sum_zmod_eq_zero (hp2 : p ≠ 2) : ∑ i : ZMod p, i = 0 := by
  have h : ∑ i : ZMod p, i = -∑ i : ZMod p, i := by
    rw [← Finset.sum_neg_distrib]
    exact (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun i => i)).symm
  have h2 : (2 : ZMod p) * ∑ i : ZMod p, i = 0 := by
    rw [two_mul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  rcases mul_eq_zero.1 h2 with h2 | h2
  · exfalso
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases Nat.prime_two.eq_one_or_self_of_dvd p this with h | h
    · exact hp.out.ne_one h
    · exact hp2 h
  · exact h2

/-- The exponent vector of `h_j(θ^(-j)) = 1 + (θ^(-j) - 1) D_j + (θ^j - 1) D_0`. -/
def hexp (j : ZMod p) : ZMod p → ZMod p := Pi.single j (-j) + Pi.single 0 j

lemma sum_hexp (hp2 : p ≠ 2) :
    ∑ j ∈ Finset.univ.erase (0 : ZMod p), hexp j = fun i => -i := by
  ext i
  rw [Finset.sum_apply]
  simp only [hexp, Pi.add_apply, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.univ.erase (0 : ZMod p), (Pi.single j (-j) : ZMod p → ZMod p) i = -i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hi
      have : i = 0 := by simpa using hi
      simp [this]
  have h2 : ∑ j ∈ Finset.univ.erase (0 : ZMod p), (Pi.single 0 j : ZMod p → ZMod p) i = 0 := by
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.single_eq_same]
      rw [Finset.sum_erase (f := fun x : ZMod p => x) (a := 0) Finset.univ rfl]
      exact sum_zmod_eq_zero hp2
    · simp [hi]
  rw [h1, h2, add_zero]

/-- `h_j(θ^(-j))` is a product of elementary units. -/
lemma diagT_hexp_isElemProd (hθc : ∀ x, Commute θ x) (hθ : θ ^ p = 1) {s : Aˣ}
    (hD : ∀ i j, D i * D j = if i = j then D i else 0)
    (hs : ∀ i, (↑s⁻¹ : A) * D i * s = D (i + 1)) {j : ZMod p} (hj : j ≠ 0) :
    IsElemProd (diagT θ D (hexp j)) := by
  -- the matrix units `E = e_{j0} = s^(-k) D_0` and `F = e_{0j} = D_0 s^k`, `k = j.val`
  set u := s ^ j.val with hu
  set E : A := ↑u⁻¹ * D 0 with hE
  set F : A := D 0 * ↑u with hF
  have hshift := D_shift_pow hs
  have hD00 : D 0 * D 0 = D 0 := by simpa using hD 0 0
  have hD00' : ∀ x, D 0 * (D 0 * x) = D 0 * x := fun x => by rw [← mul_assoc, hD00]
  have hjk : ((j.val : ℕ) : ZMod p) = j := ZMod.natCast_zmod_val j
  have hmk : -((j.val : ℕ) : ZMod p) ≠ 0 := by rw [hjk]; exact neg_ne_zero.2 hj
  have hDm0 : D (-((j.val : ℕ) : ZMod p)) * D 0 = 0 := by simp only [hD, hmk, ite_false]
  have hD0m : D 0 * D (-((j.val : ℕ) : ZMod p)) = 0 := by simp only [hD, Ne.symm hmk, ite_false]
  -- `u⁻¹ D_(-k) u = D_0`
  have hsh : (↑u⁻¹ : A) * D (-((j.val : ℕ) : ZMod p)) * ↑u = D 0 := by
    rw [hu, hshift]; simp
  have hEF : E * F = D j := by
    rw [hE, hF]
    calc (↑u⁻¹ : A) * D 0 * (D 0 * ↑u) = ↑u⁻¹ * (D 0 * D 0) * ↑u := by simp only [mul_assoc]
      _ = D j := by rw [hD00, hu, hshift, zero_add, hjk]
  have hFE : F * E = D 0 := by
    rw [hE, hF]
    simp only [mul_assoc, Units.mul_inv_cancel_left, hD00]
  have hEE : E * E = 0 := by
    rw [hE]
    -- `D_0 u⁻¹ = u⁻¹ D_(-k)`
    have : D 0 * (↑u⁻¹ : A) = ↑u⁻¹ * D (-((j.val : ℕ) : ZMod p)) := by
      rw [← hsh]; simp only [mul_assoc, Units.mul_inv, mul_one]
    calc (↑u⁻¹ : A) * D 0 * (↑u⁻¹ * D 0) = ↑u⁻¹ * (D 0 * ↑u⁻¹) * D 0 := by simp only [mul_assoc]
      _ = 0 := by rw [this, mul_assoc, mul_assoc, hDm0, mul_zero, mul_zero]
  have hFF : F * F = 0 := by
    rw [hF]
    -- `u D_0 = D_(-k) u`
    have : (↑u : A) * D 0 = D (-((j.val : ℕ) : ZMod p)) * ↑u := by
      rw [← hsh]; simp only [← mul_assoc, Units.mul_inv, one_mul]
    calc D 0 * (↑u : A) * (D 0 * ↑u) = D 0 * (↑u * D 0) * ↑u := by simp only [mul_assoc]
      _ = 0 := by rw [this, ← mul_assoc, hD0m, zero_mul, zero_mul]
  have hEFE : E * F * E = E := by
    rw [hE, hF]
    simp only [mul_assoc, Units.mul_inv_cancel_left, hD00', hD00]
  have hFEF : F * E * F = F := by
    rw [hFE, hF, ← mul_assoc, hD00]
  -- the coefficients, in the commutative ring `Subring.center A`
  have hmem : ∀ k : ℕ, θ ^ k ∈ Subring.center A :=
    fun k => Subring.mem_center_iff.2 fun g => ((hθc g).pow_left k).eq.symm
  set c : Subring.center A := ⟨θ ^ (-j).val, hmem _⟩ with hcdef
  set c' : Subring.center A := ⟨θ ^ j.val, hmem _⟩ with hc'def
  have hc : c * c' = 1 := by
    apply Subtype.ext
    change θ ^ (-j).val * θ ^ j.val = 1
    rw [← pow_val_add hθ, neg_add_cancel, pow_val_zero]
  have hsmul : ∀ (r : Subring.center A) (x : A), r • x = (r : A) * x := fun _ _ => rfl
  have hR : diagT θ D (hexp j) = 1 + (c - 1) • (E * F) + (c' - 1) • (F * E) := by
    rw [hEF, hFE, hsmul, hsmul]
    simp only [diagT, diagE]
    rw [add_assoc, Finset.sum_eq_add j 0 hj]
    · have h1 : hexp j j = -j := by simp [hexp, hj]
      have h2 : hexp j 0 = j := by simp [hexp, Ne.symm hj]
      rw [h1, h2]
      rfl
    · intro x _ hx
      have : hexp j x = 0 := by simp [hexp, hx.1, hx.2]
      simp [this]
    · simp
    · simp
  have helem : ∀ (t : Subring.center A) (X : A), X * X = 0 → IsElemProd (1 + t • X) :=
    fun t X hX => isElemProd_elem (by rw [smul_mul_smul_comm, hX, smul_zero])
  rw [hR, ← two_by_two hEE hFF hEFE hFEF hc]
  exact (((helem _ _ hEE).mul (helem _ _ hFF)).mul (helem _ _ hEE)).mul
    (((helem _ _ hEE).mul (helem _ _ hFF)).mul (helem _ _ hEE))

/-- **Lemma 2.4 (b)**: `W` is a product of elementary units (`p` odd). -/
lemma Wel_isElemProd (hp2 : p ≠ 2) (hθc : ∀ x, Commute θ x) (hθ : θ ^ p = 1) {s : Aˣ}
    (hD : ∀ i j, D i * D j = if i = j then D i else 0)
    (hs : ∀ i, (↑s⁻¹ : A) * D i * s = D (i + 1)) : IsElemProd (Wel θ D) := by
  have hW : Wel θ D =
      ((Finset.univ.erase (0 : ZMod p)).toList.map fun j => diagT θ D (hexp j)).prod := by
    rw [diagT_list_prod hθc hθ hD, Finset.sum_map_toList, sum_hexp hp2, Wel_eq_diagT]
  rw [hW]
  apply isElemProd_list_prod
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, Finset.mem_erase] at hj
  exact diagT_hexp_isElemProd hθc hθ hD hs hj.1

end Whitehead

end OddIso.Twist
