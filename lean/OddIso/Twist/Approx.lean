module

public import Mathlib

@[expose] public section

/-!
# The approximation lemma (Lemma 2.3 of the paper)

Let `A` be a `ℚ`-algebra and `p` a prime. For a subset `M ⊆ A` we write
* `invP p M = M[1/p] = {x | ∃ n, p ^ n • x ∈ M}`,
* `locP p M = M_(p) = {x | ∃ c, ¬ p ∣ c ∧ c • x ∈ M}`.

For `M` an additive subgroup these are additive subgroups, and for `M` a subring they are
subrings (`invPSubring`, `locPSubring`); moreover `M = M[1/p] ∩ M_(p)` (`mem_of_invP_locP`).

**Lemma 2.3** (`approx`). Let `Λ ⊆ A` be a subring that spans `A` over `ℚ` (in the form
`∀ x, ∃ m > 0, m • x ∈ Λ`), `Γ ⊆ A` an additive subgroup, and `W = (1 + n₁) ⋯ (1 + n_r)` a
product of elementary units (`n_i ^ 2 = 0`). If `Γ[1/p] = Λ[1/p]` and `Γ_(p) = W Λ_(p) W⁻¹`,
then `Γ = a Λ a⁻¹` for a unit `a` of `A` with `a, a⁻¹ ∈ Λ[1/p]`.

Differences with the paper:
* `Λ` and `Γ` need not be finitely generated, and `Γ` need not be a ring.
* "At `p`" we avoid the determinant: with `a = Π (1 + c n_i)` and `b = W⁻¹ a`, we show directly
  `b = 1 + W⁻¹ (a - W) ∈ Λ_(p)` and `b⁻¹ = a⁻¹ W = 1 + a⁻¹ (W - a) ∈ Λ_(p)`, using
  `a⁻¹ = Π (1 - c n_i)` (reversed) and `W⁻¹ = Π (1 - n_i)` (reversed), both in `p^(-re) Λ_(p)`,
  and `a - W ∈ p^(2re - re) Λ_(p)` for `c ≡ 1 mod p^(2re)`.
-/

namespace OddIso.Twist

section Loc

variable {A : Type*} [AddCommGroup A] (p : ℕ)

/-- `M[1/p]`: the elements `x` with `p ^ n • x ∈ M` for some `n`. -/
def invP (M : Set A) : Set A := {x | ∃ n : ℕ, p ^ n • x ∈ M}

/-- `M_(p)`: the elements `x` with `c • x ∈ M` for some `c` prime to `p`. -/
def locP (M : Set A) : Set A := {x | ∃ c : ℕ, ¬ p ∣ c ∧ c • x ∈ M}

variable {p}

lemma mem_invP {M : Set A} {x : A} : x ∈ invP p M ↔ ∃ n : ℕ, p ^ n • x ∈ M := Iff.rfl

lemma mem_locP {M : Set A} {x : A} : x ∈ locP p M ↔ ∃ c : ℕ, ¬ p ∣ c ∧ c • x ∈ M := Iff.rfl

lemma invP_mono {M N : Set A} (h : M ⊆ N) : invP p M ⊆ invP p N :=
  fun _ ⟨n, hn⟩ => ⟨n, h hn⟩

lemma locP_mono {M N : Set A} (h : M ⊆ N) : locP p M ⊆ locP p N :=
  fun _ ⟨c, hc, hcx⟩ => ⟨c, hc, h hcx⟩

variable [hp : Fact p.Prime]

section Class

variable {S : Type*} [SetLike S A] [AddSubgroupClass S A] (M : S)

omit hp [AddSubgroupClass S A] in
lemma subset_invP : (M : Set A) ⊆ invP p M := fun x hx => ⟨0, by simpa using hx⟩

omit [AddSubgroupClass S A] in
lemma subset_locP : (M : Set A) ⊆ locP p M :=
  fun x hx => ⟨1, hp.out.not_dvd_one, by simpa using hx⟩

/-- `M = M[1/p] ∩ M_(p)` for an additive subgroup `M` (Bezout). -/
lemma mem_of_invP_locP {x : A} (h1 : x ∈ invP p (M : Set A)) (h2 : x ∈ locP p (M : Set A)) :
    x ∈ M := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨c, hc, hcx⟩ := h2
  have hcop : IsCoprime ((p ^ n : ℕ) : ℤ) (c : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hc)
  obtain ⟨u, v, huv⟩ := hcop
  have hx : x = u • ((p ^ n) • x) + v • (c • x) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, huv, one_smul]
  rw [hx]
  exact add_mem (zsmul_mem hn u) (zsmul_mem hcx v)

lemma mem_iff_invP_locP {x : A} : x ∈ M ↔ x ∈ invP p (M : Set A) ∧ x ∈ locP p (M : Set A) :=
  ⟨fun h => ⟨subset_invP M h, subset_locP M h⟩, fun h => mem_of_invP_locP M h.1 h.2⟩

end Class

omit hp in
lemma zero_mem_invP {M : AddSubgroup A} : (0 : A) ∈ invP p (M : Set A) := ⟨0, by simp⟩

omit hp in
lemma add_mem_invP {M : AddSubgroup A} {x y : A} (hx : x ∈ invP p (M : Set A))
    (hy : y ∈ invP p (M : Set A)) : x + y ∈ invP p (M : Set A) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  refine ⟨n + m, ?_⟩
  rw [smul_add, pow_add]
  have h1 : (p ^ n * p ^ m) • x = p ^ m • (p ^ n • x) := by rw [mul_comm, mul_smul]
  have h2 : (p ^ n * p ^ m) • y = p ^ n • (p ^ m • y) := by rw [mul_smul]
  rw [h1, h2]
  exact add_mem (nsmul_mem hn _) (nsmul_mem hm _)

omit hp in
lemma neg_mem_invP {M : AddSubgroup A} {x : A} (hx : x ∈ invP p (M : Set A)) :
    -x ∈ invP p (M : Set A) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [smul_neg]; exact neg_mem hn⟩

lemma zero_mem_locP {M : AddSubgroup A} : (0 : A) ∈ locP p (M : Set A) :=
  ⟨1, hp.out.not_dvd_one, by simp⟩

lemma add_mem_locP {M : AddSubgroup A} {x y : A} (hx : x ∈ locP p (M : Set A))
    (hy : y ∈ locP p (M : Set A)) : x + y ∈ locP p (M : Set A) := by
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨d, hd, hdy⟩ := hy
  refine ⟨c * d, fun h => (hp.out.dvd_mul.1 h).elim hc hd, ?_⟩
  rw [smul_add]
  have h1 : (c * d) • x = d • (c • x) := by rw [mul_comm, mul_smul]
  have h2 : (c * d) • y = c • (d • y) := by rw [mul_smul]
  rw [h1, h2]
  exact add_mem (nsmul_mem hcx _) (nsmul_mem hdy _)

omit hp in
lemma neg_mem_locP {M : AddSubgroup A} {x : A} (hx : x ∈ locP p (M : Set A)) :
    -x ∈ locP p (M : Set A) := by
  obtain ⟨c, hc, hcx⟩ := hx
  exact ⟨c, hc, by rw [smul_neg]; exact neg_mem hcx⟩

/-- `M[1/p]` as an additive subgroup. -/
def invPAddSubgroup (M : AddSubgroup A) : AddSubgroup A where
  carrier := invP p (M : Set A)
  zero_mem' := zero_mem_invP
  add_mem' := add_mem_invP
  neg_mem' := neg_mem_invP

/-- `M_(p)` as an additive subgroup. -/
def locPAddSubgroup (M : AddSubgroup A) : AddSubgroup A where
  carrier := locP p (M : Set A)
  zero_mem' := zero_mem_locP
  add_mem' := add_mem_locP
  neg_mem' := neg_mem_locP

omit hp in
/-- `M[1/p]` is `p`-saturated. -/
lemma mem_invP_of_pow_smul {M : Set A} {x : A} {k : ℕ} (h : p ^ k • x ∈ invP p M) :
    x ∈ invP p M := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + k, by rwa [pow_add, mul_smul]⟩

/-- `M_(p)` is saturated for integers prime to `p`. -/
lemma mem_locP_of_smul {M : Set A} {x : A} {c : ℕ} (hc : ¬ p ∣ c) (h : c • x ∈ locP p M) :
    x ∈ locP p M := by
  obtain ⟨d, hd, hdx⟩ := h
  exact ⟨d * c, fun h => (hp.out.dvd_mul.1 h).elim hd hc, by rwa [mul_smul]⟩

end Loc

section Ring

variable {R : Type*} [Ring R] {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- `Λ[1/p]` as a subring. -/
def invPSubring (Λ : Subring R) : Subring R where
  carrier := invP p (Λ : Set R)
  zero_mem' := zero_mem_invP (M := Λ.toAddSubgroup)
  add_mem' := add_mem_invP (M := Λ.toAddSubgroup)
  neg_mem' := neg_mem_invP (M := Λ.toAddSubgroup)
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← smul_mul_smul_comm]
    exact Λ.mul_mem hn hm

variable (p) in
/-- `Λ_(p)` as a subring. -/
def locPSubring (Λ : Subring R) : Subring R where
  carrier := locP p (Λ : Set R)
  zero_mem' := zero_mem_locP (M := Λ.toAddSubgroup)
  add_mem' := add_mem_locP (M := Λ.toAddSubgroup)
  neg_mem' := neg_mem_locP (M := Λ.toAddSubgroup)
  one_mem' := ⟨1, hp.out.not_dvd_one, by simp⟩
  mul_mem' := by
    rintro x y ⟨c, hc, hcx⟩ ⟨d, hd, hdy⟩
    refine ⟨c * d, fun h => (hp.out.dvd_mul.1 h).elim hc hd, ?_⟩
    rw [← smul_mul_smul_comm]
    exact Λ.mul_mem hcx hdy

omit hp in
@[simp] lemma mem_invPSubring {Λ : Subring R} {x : R} :
    x ∈ invPSubring p Λ ↔ x ∈ invP p (Λ : Set R) := Iff.rfl

@[simp] lemma mem_locPSubring {Λ : Subring R} {x : R} :
    x ∈ locPSubring p Λ ↔ x ∈ locP p (Λ : Set R) := Iff.rfl

end Ring

section Approx

variable {A : Type*} [Ring A] [Algebra ℚ A] {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- `p ^ k L` for `k : ℤ`: the elements `x` with `p ^ (-k) • x ∈ L`. -/
def pL (L : Set A) (k : ℤ) : Set A := {x | ((p : ℚ) ^ (-k)) • x ∈ L}

lemma p_ne_zero_rat : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

omit hp in
lemma mem_pL_zero {L : Subring A} {x : A} : x ∈ pL p L 0 ↔ x ∈ L := by
  simp [pL]

omit hp in
lemma one_mem_pL_zero {L : Subring A} : (1 : A) ∈ pL p L 0 := mem_pL_zero.2 L.one_mem

omit hp in
lemma zero_mem_pL {L : Subring A} {k : ℤ} : (0 : A) ∈ pL p L k := by
  simp [pL, L.zero_mem]

lemma pL_mono {L : Subring A} {k m : ℤ} (hkm : k ≤ m) {x : A} (hx : x ∈ pL p L m) :
    x ∈ pL p L k := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hkm)
  have hx' : ((p : ℚ) ^ (-k)) • x = (p ^ N : ℕ) • (((p : ℚ) ^ (-m)) • x) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ p_ne_zero_rat]
    congr 1
    omega
  simp only [pL, Set.mem_ofPred_eq] at hx ⊢
  rw [hx']
  exact nsmul_mem hx _

omit hp in
lemma pL_congr {L : Set A} {k m : ℤ} (h : k = m) {x : A} (hx : x ∈ pL p L k) : x ∈ pL p L m :=
  h ▸ hx

omit hp in
lemma add_mem_pL {L : Subring A} {k : ℤ} {x y : A} (hx : x ∈ pL p L k) (hy : y ∈ pL p L k) :
    x + y ∈ pL p L k := by
  simp only [pL, Set.mem_ofPred_eq, smul_add] at hx hy ⊢
  exact L.add_mem hx hy

omit hp in
lemma neg_mem_pL {L : Subring A} {k : ℤ} {x : A} (hx : x ∈ pL p L k) : -x ∈ pL p L k := by
  simp only [pL, Set.mem_ofPred_eq, smul_neg] at hx ⊢
  exact L.neg_mem hx

omit hp in
lemma sub_mem_pL {L : Subring A} {k : ℤ} {x y : A} (hx : x ∈ pL p L k) (hy : y ∈ pL p L k) :
    x - y ∈ pL p L k := by
  rw [sub_eq_add_neg]; exact add_mem_pL hx (neg_mem_pL hy)

lemma mul_mem_pL {L : Subring A} {k m : ℤ} {x y : A} (hx : x ∈ pL p L k) (hy : y ∈ pL p L m) :
    x * y ∈ pL p L (k + m) := by
  simp only [pL, Set.mem_ofPred_eq] at hx hy ⊢
  have : ((p : ℚ) ^ (-(k + m))) • (x * y) = (((p : ℚ) ^ (-k)) • x) * (((p : ℚ) ^ (-m)) • y) := by
    rw [smul_mul_smul_comm, ← zpow_add₀ p_ne_zero_rat, neg_add]
  rw [this]
  exact L.mul_mem hx hy

omit hp in
lemma zsmul_mem_pL {L : Subring A} {k : ℤ} {x : A} (z : ℤ) (hx : x ∈ pL p L k) :
    z • x ∈ pL p L k := by
  simp only [pL, Set.mem_ofPred_eq] at hx ⊢
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm, ← smul_smul, Int.cast_smul_eq_zsmul]
  exact zsmul_mem hx z

lemma ppow_smul_mem_pL {L : Subring A} {k : ℤ} {x : A} (N : ℕ) (t : ℤ) (hx : x ∈ pL p L k) :
    (((p : ℤ) ^ N * t) • x) ∈ pL p L (k + N) := by
  simp only [pL, Set.mem_ofPred_eq] at hx ⊢
  have hp0 : (p : ℚ) ≠ 0 := p_ne_zero_rat
  have : ((p : ℚ) ^ (-(k + N))) • (((p : ℤ) ^ N * t) • x) = t • (((p : ℚ) ^ (-k)) • x) := by
    simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    congr 1
    push_cast
    rw [neg_add, zpow_add₀ hp0, zpow_neg (p : ℚ) (N : ℤ), zpow_natCast]
    have hpN : (p : ℚ) ^ N ≠ 0 := pow_ne_zero N hp0
    field_simp
  rw [this]
  exact zsmul_mem hx t

/-- The product `(1 + t • n₁) ⋯ (1 + t • n_r)`. -/
def eprod (t : ℤ) (l : List A) : A := (l.map fun n => 1 + t • n).prod

omit [Algebra ℚ A] in
@[simp] lemma eprod_nil (t : ℤ) : eprod t ([] : List A) = 1 := by simp [eprod]

omit [Algebra ℚ A] in
lemma eprod_cons (t : ℤ) (n : A) (l : List A) :
    eprod t (n :: l) = (1 + t • n) * eprod t l := by simp [eprod]

omit [Algebra ℚ A] in
lemma eprod_append_singleton (t : ℤ) (n : A) (l : List A) :
    eprod t (l ++ [n]) = eprod t l * (1 + t • n) := by simp [eprod]

omit [Algebra ℚ A] in
lemma elem_mul_elem {n : A} (hn : n * n = 0) (t : ℤ) : (1 + t • n) * (1 + (-t) • n) = 1 := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, hn, smul_zero,
    add_zero, neg_smul, add_neg_cancel_right]

omit [Algebra ℚ A] in
lemma eprod_mul_eprod_reverse {l : List A} (hl : ∀ n ∈ l, n * n = 0) (t : ℤ) :
    eprod t l * eprod (-t) l.reverse = 1 := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.reverse_cons, eprod_cons, eprod_append_singleton]
    have h1 := ih (fun m hm => hl m (List.mem_cons_of_mem n hm))
    have h2 := elem_mul_elem (hl n List.mem_cons_self) t
    calc (1 + t • n) * eprod t l * (eprod (-t) l.reverse * (1 + -t • n))
        = (1 + t • n) * (eprod t l * eprod (-t) l.reverse) * (1 + -t • n) := by
          simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]

omit [Algebra ℚ A] in
lemma eprod_reverse_mul_eprod {l : List A} (hl : ∀ n ∈ l, n * n = 0) (t : ℤ) :
    eprod (-t) l.reverse * eprod t l = 1 := by
  have := eprod_mul_eprod_reverse (l := l.reverse)
    (fun n hn => hl n (List.mem_reverse.1 hn)) (-t)
  rwa [neg_neg, List.reverse_reverse] at this

lemma eprod_mem_pL {L : Subring A} {e : ℤ} (he : 0 ≤ e) {l : List A}
    (hl : ∀ n ∈ l, n ∈ pL p L (-e)) (t : ℤ) : eprod t l ∈ pL p L (-(e * l.length)) := by
  induction l with
  | nil => simpa using one_mem_pL_zero
  | cons n l ih =>
    rw [eprod_cons]
    have h1 : 1 + t • n ∈ pL p L (-e) :=
      add_mem_pL (pL_mono (by omega) one_mem_pL_zero) (zsmul_mem_pL t (hl n List.mem_cons_self))
    have h2 := ih (fun m hm => hl m (List.mem_cons_of_mem n hm))
    refine pL_congr ?_ (mul_mem_pL h1 h2)
    simp only [List.length_cons]
    push_cast
    ring

lemma eprod_sub_mem_pL {L : Subring A} {e : ℤ} (he : 0 ≤ e) {l : List A}
    (hl : ∀ n ∈ l, n ∈ pL p L (-e)) (N : ℕ) {t₁ t₂ t : ℤ} (ht : t₁ - t₂ = (p : ℤ) ^ N * t) :
    eprod t₁ l - eprod t₂ l ∈ pL p L (N - e * l.length) := by
  induction l with
  | nil => simpa using zero_mem_pL
  | cons n l ih =>
    rw [eprod_cons, eprod_cons]
    have hn := hl n List.mem_cons_self
    have hl' : ∀ m ∈ l, m ∈ pL p L (-e) := fun m hm => hl m (List.mem_cons_of_mem n hm)
    have key : (1 + t₁ • n) * eprod t₁ l - (1 + t₂ • n) * eprod t₂ l =
        (1 + t₁ • n) * (eprod t₁ l - eprod t₂ l) + ((t₁ - t₂) • n) * eprod t₂ l := by
      simp only [sub_smul, add_mul, sub_mul, mul_sub, one_mul]
      abel
    rw [key, ht]
    have h1 : 1 + t₁ • n ∈ pL p L (-e) :=
      add_mem_pL (pL_mono (by omega) one_mem_pL_zero) (zsmul_mem_pL t₁ hn)
    apply add_mem_pL
    · refine pL_congr ?_ (mul_mem_pL h1 (ih hl'))
      simp only [List.length_cons]
      push_cast
      ring
    · refine pL_congr ?_ (mul_mem_pL (ppow_smul_mem_pL N t hn) (eprod_mem_pL he hl' t₂))
      simp only [List.length_cons]
      push_cast
      ring

/-- **Lemma 2.3** (approximation). Let `A` be a `ℚ`-algebra, `Λ ⊆ A` a subring spanning `A`
over `ℚ`, `Γ ⊆ A` an additive subgroup, and `W = (1 + n₁) ⋯ (1 + n_r)` with `n_i ^ 2 = 0`.
If `Γ[1/p] = Λ[1/p]` and `Γ_(p) = W Λ_(p) W⁻¹`, then `Γ = a Λ a⁻¹` for a unit `a` of `A`
with `a, a⁻¹ ∈ Λ[1/p]`. -/
theorem approx (Λ : Subring A) (Γ : AddSubgroup A)
    (hspan : ∀ x : A, ∃ m : ℕ, 0 < m ∧ m • x ∈ Λ)
    (W : Aˣ) (l : List A) (hl : ∀ n ∈ l, n * n = 0) (hW : (W : A) = (l.map (1 + ·)).prod)
    (h1 : ∀ x, x ∈ invP p (Γ : Set A) ↔ x ∈ invP p (Λ : Set A))
    (h2 : ∀ x, x ∈ locP p (Γ : Set A) ↔ (↑W⁻¹ : A) * x * W ∈ locP p (Λ : Set A)) :
    ∃ a : Aˣ, (a : A) ∈ invP p (Λ : Set A) ∧ (↑a⁻¹ : A) ∈ invP p (Λ : Set A) ∧
      ∀ x, x ∈ Γ ↔ (↑a⁻¹ : A) * x * a ∈ Λ := by
  classical
  -- `W` and `W⁻¹` as products
  have hW1 : (W : A) = eprod 1 l := by rw [hW]; simp [eprod]
  have hWinv : (↑W⁻¹ : A) = eprod (-1) l.reverse :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hW1]; exact eprod_mul_eprod_reverse hl 1)
  -- a common denominator `p ^ e * c₀` for the `n_i`
  choose m hm0 hm using hspan
  have hM0 : 0 < (l.map m).prod := by
    apply List.prod_pos
    intro k hk
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hk
    exact hm0 n
  have hMn : ∀ n ∈ l, (l.map m).prod • n ∈ Λ := by
    intro n hn
    obtain ⟨k, hk⟩ := List.dvd_prod (List.mem_map_of_mem (f := m) hn)
    rw [hk, mul_comm, mul_smul]
    exact nsmul_mem (hm n) k
  obtain ⟨e, c₀, hc₀, hMe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0.ne' p hp.out.ne_one
  -- the integer `c ≡ 0 mod c₀`, `c ≡ 1 mod p ^ (2 e r)`
  have hcop : IsCoprime (c₀ : ℤ) ((p ^ (2 * e * l.length) : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hc₀).symm
  obtain ⟨u, v, huv⟩ := hcop
  have hc1 : u * c₀ - 1 = (p : ℤ) ^ (2 * e * l.length) * (-v) := by
    push_cast at huv; linear_combination huv
  have hc2 : 1 - u * c₀ = (p : ℤ) ^ (2 * e * l.length) * v := by
    push_cast at huv; linear_combination -huv
  -- the `n_i` lie in `p ^ (-e) Λ_(p)`
  have hnL : ∀ n ∈ l, n ∈ pL p (locPSubring p Λ : Set A) (-(e : ℤ)) := by
    intro n hn
    simp only [pL, neg_neg, zpow_natCast, Set.mem_ofPred_eq, SetLike.mem_coe, mem_locPSubring]
    refine ⟨c₀, hc₀, ?_⟩
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, smul_smul, mul_comm, ← hMe]
    exact hMn n hn
  -- `c n_i ∈ Λ[1/p]`
  have hcn : ∀ n ∈ l, (u * (c₀ : ℤ)) • n ∈ invPSubring p Λ := by
    intro n hn
    refine ⟨e, ?_⟩
    have : p ^ e • ((u * (c₀ : ℤ)) • n) = u • ((l.map m).prod • n) := by
      rw [hMe, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [this]
    exact zsmul_mem (hMn n hn) _
  have ha : eprod (u * (c₀ : ℤ)) l ∈ invPSubring p Λ := by
    apply Subring.list_prod_mem
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    exact add_mem (one_mem _) (hcn n hn)
  have ha' : eprod (-(u * (c₀ : ℤ))) l.reverse ∈ invPSubring p Λ := by
    apply Subring.list_prod_mem
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    rw [neg_smul]
    exact add_mem (one_mem _) (neg_mem (hcn n (List.mem_reverse.1 hn)))
  have haa' : eprod (u * (c₀ : ℤ)) l * eprod (-(u * (c₀ : ℤ))) l.reverse = 1 :=
    eprod_mul_eprod_reverse hl _
  have ha'a : eprod (-(u * (c₀ : ℤ))) l.reverse * eprod (u * (c₀ : ℤ)) l = 1 :=
    eprod_reverse_mul_eprod hl _
  -- at `p`
  have he0 : (0 : ℤ) ≤ e := by positivity
  have hnL' : ∀ n ∈ l.reverse, n ∈ pL p (locPSubring p Λ : Set A) (-(e : ℤ)) :=
    fun n hn => hnL n (List.mem_reverse.1 hn)
  have hWm := eprod_mem_pL he0 hnL' (-1)
  have ham := eprod_mem_pL he0 hnL' (-(u * (c₀ : ℤ)))
  have haW := eprod_sub_mem_pL he0 hnL (2 * e * l.length) hc1
  have hWa := eprod_sub_mem_pL he0 hnL (2 * e * l.length) hc2
  rw [List.length_reverse] at hWm ham
  have hidx : -((e : ℤ) * l.length) + (((2 * e * l.length : ℕ) : ℤ) - e * l.length) = 0 := by
    push_cast; ring
  have hb : eprod (-1) l.reverse * eprod (u * (c₀ : ℤ)) l ∈ locPSubring p Λ := by
    have : eprod (-1) l.reverse * eprod (u * (c₀ : ℤ)) l =
        1 + eprod (-1) l.reverse * (eprod (u * (c₀ : ℤ)) l - eprod 1 l) := by
      rw [mul_sub, eprod_reverse_mul_eprod hl 1]; abel
    rw [this]
    exact add_mem (one_mem _) (mem_pL_zero.1 (pL_congr hidx (mul_mem_pL hWm haW)))
  have hb' : eprod (-(u * (c₀ : ℤ))) l.reverse * eprod 1 l ∈ locPSubring p Λ := by
    have : eprod (-(u * (c₀ : ℤ))) l.reverse * eprod 1 l =
        1 + eprod (-(u * (c₀ : ℤ))) l.reverse * (eprod 1 l - eprod (u * (c₀ : ℤ)) l) := by
      rw [mul_sub, ha'a]; abel
    rw [this]
    exact add_mem (one_mem _) (mem_pL_zero.1 (pL_congr hidx (mul_mem_pL ham hWa)))
  -- conclusion
  refine ⟨⟨eprod (u * (c₀ : ℤ)) l, eprod (-(u * (c₀ : ℤ))) l.reverse, haa', ha'a⟩, ha, ha', ?_⟩
  intro x
  simp only [Units.inv_mk, Units.val_mk]
  have hcancel : ∀ y, eprod (u * (c₀ : ℤ)) l * (eprod (-(u * (c₀ : ℤ))) l.reverse * y) = y := by
    intro y; rw [← mul_assoc, haa', one_mul]
  constructor
  · intro hx
    rw [mem_iff_invP_locP Λ (p := p)]
    constructor
    · have := (h1 x).1 (subset_invP Γ hx)
      exact (invPSubring p Λ).mul_mem ((invPSubring p Λ).mul_mem ha' this) ha
    · have h := (h2 x).1 (subset_locP Γ hx)
      have : eprod (-(u * (c₀ : ℤ))) l.reverse * x * eprod (u * (c₀ : ℤ)) l =
          (eprod (-(u * (c₀ : ℤ))) l.reverse * eprod 1 l) * ((↑W⁻¹ : A) * x * W) *
            (eprod (-1) l.reverse * eprod (u * (c₀ : ℤ)) l) := by
        rw [← hW1, ← hWinv]
        simp only [mul_assoc, Units.mul_inv_cancel_left]
      rw [this]
      exact (locPSubring p Λ).mul_mem ((locPSubring p Λ).mul_mem hb' h) hb
  · intro hx
    apply mem_of_invP_locP Γ (p := p)
    · rw [h1]
      have : x = eprod (u * (c₀ : ℤ)) l * (eprod (-(u * (c₀ : ℤ))) l.reverse * x * eprod (u * (c₀ : ℤ)) l) *
          eprod (-(u * (c₀ : ℤ))) l.reverse := by
        simp only [mul_assoc, haa', mul_one]
        rw [hcancel]
      rw [this]
      exact (invPSubring p Λ).mul_mem ((invPSubring p Λ).mul_mem ha (subset_invP Λ hx)) ha'
    · rw [h2]
      have : (↑W⁻¹ : A) * x * W = (eprod (-1) l.reverse * eprod (u * (c₀ : ℤ)) l) *
          (eprod (-(u * (c₀ : ℤ))) l.reverse * x * eprod (u * (c₀ : ℤ)) l) *
            (eprod (-(u * (c₀ : ℤ))) l.reverse * eprod 1 l) := by
        rw [← hW1, ← hWinv]
        simp only [mul_assoc, hcancel]
      rw [this]
      exact (locPSubring p Λ).mul_mem ((locPSubring p Λ).mul_mem hb (subset_locP Λ hx)) hb'

end Approx

end OddIso.Twist
