module

public import Mathlib

@[expose] public section

/-!
# The smallest order of the construction (Remark 8.4 of the paper)

For distinct odd primes `p`, `q`, put `e = 2` if `p = 3` and `e = 1` if `p ≥ 5`,
`γ = e + 1 + val_p(q - 1)`, and let `f` be the multiplicative order of `q` modulo `p^γ`. The
groups of Theorem A have order

  `N(p, q) = p^(11 + e + γ) · q^(f (p + 3p²))`.

Remark 8.4 (`rem:orders`) says that the smallest of these orders is `N(3, 53) = 3^16 · 53^60`.
`example_3_53_minimal` proves this, together with uniqueness: `N(p, q) = 3^16 · 53^60` only for
`(p, q) = (3, 53)`.

The proof follows the remark.
* `p ≥ 5`: `p^γ ∣ q^f - 1` gives `q^f ≥ p^γ + 1 ≥ 26`, so `N(p, q) ≥ 5^14 · 26^80`, which is
  larger than `3^16 · 53^60`.
* `p = 3`: then `N(3, q) = 3^(13 + γ) · (q^f)^30` with `γ ≥ 3`, and `q^f ≥ 53²`, with equality
  only for `q = 53`, `f = 2` (`three_pow_le`). If `3 ∣ q - 1`, the lifting-the-exponent lemma
  gives `27 ∣ f`. Otherwise `γ = 3`, `27 ∣ q^f - 1`, and a computation modulo `27` shows that
  `f = 2` forces `q ≡ -1 (mod 27)`, hence `q ≥ 53`; `f = 3` is impossible; `f = 4` forces
  `q ≡ -1 (mod 27)` again; and for `f ≥ 5`, `q^f ≥ 5^5 > 53²`.
-/

namespace OddIso

namespace Minimal

/-- `n ∣ q^f - 1` for `f` the order of `q` modulo `n`. -/
theorem dvd_pow_orderOf_sub_one {n q : ℕ} : n ∣ q ^ orderOf (q : ZMod n) - 1 := by
  have h : ((q ^ orderOf (q : ZMod n) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    exact pow_orderOf_eq_one _
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos (orderOf ((0 : ℕ) : ZMod n)) with h0 | h0
    · rw [h0]; simp
    · rw [zero_pow h0.ne']; simp
  · exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq)).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).symm

/-- The order of `q` modulo `n > 0` is positive when `q` is prime to `n`. -/
theorem orderOf_pos_of_coprime {n q : ℕ} (hn : 0 < n) (h : Nat.Coprime q n) :
    0 < orderOf (q : ZMod n) := by
  have hu : ((q : ZMod n)) ^ Nat.totient n = 1 := by
    rw [← ZMod.coe_unitOfCoprime q h, ← Units.val_pow_eq_pow_val, ZMod.pow_totient,
      Units.val_one]
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.totient_pos.mpr hn, hu⟩)

/-- **The case `p = 3`.** If `q ≠ 2, 3` is prime, `f ≥ 1` and `3^(3 + val_3(q - 1)) ∣ q^f - 1`,
then `q^f ≥ 53²`, with equality only for `q = 53`. -/
theorem three_pow_le {q f : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hf : 0 < f)
    (hdvd : 3 ^ (3 + padicValNat 3 (q - 1)) ∣ q ^ f - 1) :
    53 ^ 2 ≤ q ^ f ∧ (q ^ f = 53 ^ 2 → q = 53) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq5 : 5 ≤ q := by
    have h2 := hq.two_le
    have h4 : q ≠ 4 := by rintro rfl; norm_num at hq
    omega
  have hqf : 1 < q ^ f := Nat.one_lt_pow hf.ne' (by omega)
  have h3q : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  by_cases h3 : 3 ∣ q - 1
  · -- `q ≡ 1 (mod 3)`: lifting the exponent gives `27 ∣ f`.
    have hlte := Nat.multiplicity_pow_sub_pow (p := 3) (by decide) (x := q) (y := 1) (by omega)
      h3 (by omega) hf.ne'
    rw [one_pow] at hlte
    have hne : q ^ f - 1 ≠ 0 := by omega
    have hle := (multiplicity_dvd_iff_le hne).mp hdvd
    rw [hlte, Nat.padicValNat_def] at hle
    have h27 : 3 ^ 3 ∣ f := (multiplicity_dvd_iff_le hf.ne').mpr (by omega)
    have hf27 : 27 ≤ f := Nat.le_of_dvd hf (by simpa using h27)
    have : 53 ^ 2 < q ^ f :=
      calc 53 ^ 2 < 5 ^ 27 := by norm_num
        _ ≤ q ^ 27 := Nat.pow_le_pow_left hq5 27
        _ ≤ q ^ f := Nat.pow_le_pow_right (by omega) hf27
    exact ⟨this.le, fun h => absurd h this.ne'⟩
  · -- `q ≡ 2 (mod 3)`: then `γ = 3` and we work modulo `27`.
    have hv : padicValNat 3 (q - 1) = 0 := by
      rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h3
    rw [hv] at hdvd
    have hmod : q ^ f % 27 = 1 := by
      have : 27 ∣ q ^ f - 1 := by simpa using hdvd
      omega
    have hq3' : q % 27 % 3 = 2 := by omega
    have hr : q % 27 < 27 := Nat.mod_lt _ (by norm_num)
    -- `q ≡ -1 (mod 27)` forces `q ≥ 53`, as `26` is not prime.
    have big : q % 27 = 26 → 53 ≤ q := by
      intro h
      by_contra hlt
      have : q = 26 := by omega
      subst this
      norm_num at hq
    rcases Nat.lt_or_ge f 5 with hf5 | hf5
    · interval_cases f
      · -- `f = 1`
        exact absurd (by simpa using hmod : q % 27 = 1) (by omega)
      · -- `f = 2`
        have h26 : q % 27 = 26 := by
          rw [Nat.pow_mod] at hmod
          have key : ∀ r < 27, r ^ 2 % 27 = 1 → r % 3 = 2 → r = 26 := by decide
          exact key _ hr hmod hq3'
        have h53 := big h26
        refine ⟨Nat.pow_le_pow_left h53 2, fun h => ?_⟩
        exact Nat.pow_left_injective (by norm_num) h
      · -- `f = 3`
        rw [Nat.pow_mod] at hmod
        have key : ∀ r < 27, r ^ 3 % 27 = 1 → r % 3 = 2 → False := by decide
        exact (key _ hr hmod hq3').elim
      · -- `f = 4`
        have h26 : q % 27 = 26 := by
          rw [Nat.pow_mod] at hmod
          have key : ∀ r < 27, r ^ 4 % 27 = 1 → r % 3 = 2 → r = 26 := by decide
          exact key _ hr hmod hq3'
        have h53 := big h26
        have : 53 ^ 2 < q ^ 4 :=
          calc 53 ^ 2 < 53 ^ 4 := by norm_num
            _ ≤ q ^ 4 := Nat.pow_le_pow_left h53 4
        exact ⟨this.le, fun h => absurd h this.ne'⟩
    · have : 53 ^ 2 < q ^ f :=
        calc 53 ^ 2 < 5 ^ 5 := by norm_num
          _ ≤ q ^ 5 := Nat.pow_le_pow_left hq5 5
          _ ≤ q ^ f := Nat.pow_le_pow_right (by omega) hf5
      exact ⟨this.le, fun h => absurd h this.ne'⟩

/-- **Remark 8.4.** The order `p^(11 + e + γ) · q^(f (p + 3p²))` of the groups of Theorem A is at
least `3^16 · 53^60`, with equality exactly for `(p, q) = (3, 53)`. -/
theorem example_3_53_minimal (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (e γ f : ℕ) (he : e = if p = 3 then 2 else 1)
    (hγ : γ = e + 1 + padicValNat p (q - 1)) (hf : f = orderOf (q : ZMod (p ^ γ))) :
    3 ^ 16 * 53 ^ 60 ≤ p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2)) ∧
      (p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2)) = 3 ^ 16 * 53 ^ 60 ↔ p = 3 ∧ q = 53) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime q (p ^ γ) :=
    Nat.Coprime.pow_right γ ((Nat.coprime_primes hq hp).mpr hpq.symm)
  have hf0 : 0 < f := hf ▸ orderOf_pos_of_coprime (pow_pos hp.pos γ) hcop
  have hdvd : p ^ γ ∣ q ^ f - 1 := hf ▸ dvd_pow_orderOf_sub_one
  rw [pow_mul]
  by_cases h3 : p = 3
  · subst h3
    have he2 : e = 2 := by simpa using he
    subst he2
    have hq3 : q ≠ 3 := fun h => hpq h.symm
    have hγ3 : γ = 3 + padicValNat 3 (q - 1) := by omega
    obtain ⟨hle, heq⟩ := three_pow_le hq hq2 hq3 hf0 (hγ3 ▸ hdvd)
    have h30 : (3 : ℕ) + 3 * 3 ^ 2 = 30 := by norm_num
    rw [h30]
    have hP : 3 ^ 16 ≤ 3 ^ (11 + 2 + γ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hQ : 53 ^ 60 ≤ (q ^ f) ^ 30 := by
      calc 53 ^ 60 = (53 ^ 2) ^ 30 := by norm_num
        _ ≤ (q ^ f) ^ 30 := Nat.pow_le_pow_left hle 30
    refine ⟨Nat.mul_le_mul hP hQ, ⟨fun h => ⟨rfl, ?_⟩, fun ⟨_, h53⟩ => ?_⟩⟩
    · -- equality forces `q^f = 53²`, hence `q = 53`
      apply heq
      by_contra hne
      have hlt : 53 ^ 2 < q ^ f := lt_of_le_of_ne hle (Ne.symm hne)
      have hQ' : 53 ^ 60 < (q ^ f) ^ 30 := by
        calc 53 ^ 60 = (53 ^ 2) ^ 30 := by norm_num
          _ < (q ^ f) ^ 30 := Nat.pow_lt_pow_left hlt (by norm_num)
      have := Nat.mul_lt_mul_of_le_of_lt hP hQ' (by positivity)
      omega
    · -- `(3, 53)`: `γ = 3` and `f = 2`
      subst h53
      have hv : padicValNat 3 (53 - 1) = 0 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd (by norm_num)
      have hγ' : γ = 3 := by omega
      subst hγ'
      have hf2 : f = 2 := by
        rw [hf]; exact orderOf_eq_prime (by decide) (by decide)
      subst hf2
      norm_num
  · -- `p ≥ 5`
    have he1 : e = 1 := by simp [h3] at he; exact he
    subst he1
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    have hγ2 : 2 ≤ γ := by omega
    have hqf : 26 ≤ q ^ f := by
      have h1 : 1 < q ^ f := Nat.one_lt_pow hf0.ne' hq.one_lt
      have hle : p ^ γ ≤ q ^ f - 1 := Nat.le_of_dvd (by omega) hdvd
      have : 25 ≤ p ^ γ :=
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
          _ ≤ p ^ γ := Nat.pow_le_pow_right (by omega) hγ2
      omega
    have hexp : 80 ≤ p + 3 * p ^ 2 := by nlinarith
    have hP : 5 ^ 14 ≤ p ^ (11 + 1 + γ) :=
      calc 5 ^ 14 ≤ p ^ 14 := Nat.pow_le_pow_left hp5 14
        _ ≤ p ^ (11 + 1 + γ) := Nat.pow_le_pow_right (by omega) (by omega)
    have hQ : 26 ^ 80 ≤ (q ^ f) ^ (p + 3 * p ^ 2) :=
      calc 26 ^ 80 ≤ (q ^ f) ^ 80 := Nat.pow_le_pow_left hqf 80
        _ ≤ (q ^ f) ^ (p + 3 * p ^ 2) := Nat.pow_le_pow_right (by omega) hexp
    have hbig : 3 ^ 16 * 53 ^ 60 < 5 ^ 14 * 26 ^ 80 := by norm_num
    have hlt : 3 ^ 16 * 53 ^ 60 < p ^ (11 + 1 + γ) * (q ^ f) ^ (p + 3 * p ^ 2) :=
      lt_of_lt_of_le hbig (Nat.mul_le_mul hP hQ)
    exact ⟨hlt.le, ⟨fun h => absurd h hlt.ne', fun ⟨h, _⟩ => absurd h h3⟩⟩

end Minimal

end OddIso

end
