module

public import OddIso.GroupQ
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
# The field `k = 𝔽_{q²}` and the root of unity `ζ` (§4)

For a prime `q` with `p^β ∣ q + 1`:
* `k = GaloisField q 2` has `q²` elements and characteristic `q`;
* `q` is odd, so `2 ≠ 0` in `k`;
* `k` contains a primitive `p^β`-th root of unity `ζ` (`p^β ∣ q + 1 ∣ q² - 1`, `kˣ` cyclic);
* `Fr(ζ) = ζ^q = ζ⁻¹`;
* `ω = ζ^(p^(β-1))` (indeed any primitive `p`-th root of unity) is not in `𝔽_q`, since
  `p ∤ q - 1`;
* `p ≠ q`.
-/

noncomputable section

namespace OddIso

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] (q : ℕ) [hq : Fact q.Prime]

/-- `k = 𝔽_{q²}`. -/
abbrev kF : Type := GaloisField q 2

theorem card_kF : Nat.card (kF q) = q ^ 2 := GaloisField.card q 2 (by norm_num)

variable {p q}

theorem nine_le_pow_gammaP : 9 ≤ p ^ gammaP p := by
  have h3 : 3 ≤ p := by
    have h2 := hp.out.two_le
    have hne : p ≠ 2 := Fact.out
    omega
  calc 9 = 3 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left h3 2
    _ ≤ p ^ gammaP p := Nat.pow_le_pow_right hp.out.pos (two_le_gammaP p)

theorem q_ne_two (hpq : p ^ gammaP p ∣ q + 1) : q ≠ 2 := by
  rintro rfl
  have := Nat.le_of_dvd (by norm_num) hpq
  have := nine_le_pow_gammaP (p := p)
  omega

theorem two_ne_zero_kF (hpq : p ^ gammaP p ∣ q + 1) : (2 : kF q) ≠ 0 := by
  have h : ((2 : ℕ) : kF q) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (kF q) q]
    intro hd
    exact q_ne_two hpq ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 hd)
  exact_mod_cast h

omit hp [Fact (p ≠ 2)] in
theorem pow_gammaP_dvd_card_units (hpq : p ^ gammaP p ∣ q + 1) :
    p ^ gammaP p ∣ Nat.card (kF q)ˣ := by
  rw [Nat.card_units, card_kF]
  refine hpq.trans ⟨q - 1, ?_⟩
  have hq1 : 1 ≤ q := hq.out.one_lt.le
  zify [hq1, Nat.one_le_pow 2 q hq.out.pos]
  ring

omit hp [Fact (p ≠ 2)] in
theorem exists_zeta (hpq : p ^ gammaP p ∣ q + 1) :
    ∃ ζ : kF q, IsPrimitiveRoot ζ (p ^ gammaP p) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (kF q)ˣ)
  have hd := pow_gammaP_dvd_card_units hpq
  have hpos : 0 < Nat.card (kF q)ˣ := Nat.card_pos
  refine ⟨((g ^ (Nat.card (kF q)ˣ / p ^ gammaP p) : (kF q)ˣ) : kF q), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have h := orderOf_pow_orderOf_div (x := g) (n := p ^ gammaP p) (by rw [hg]; exact hpos.ne')
    (by rw [hg]; exact hd)
  rw [hg] at h
  have := IsPrimitiveRoot.orderOf (g ^ (Nat.card (kF q)ˣ / p ^ gammaP p))
  rwa [h] at this

/-- A fixed primitive `p^β`-th root of unity `ζ ∈ k`. -/
def zeta (hpq : p ^ gammaP p ∣ q + 1) : kF q := (exists_zeta hpq).choose

omit hp [Fact (p ≠ 2)] in
theorem zeta_prim (hpq : p ^ gammaP p ∣ q + 1) : IsPrimitiveRoot (zeta hpq) (p ^ gammaP p) :=
  (exists_zeta hpq).choose_spec

omit [Fact (p ≠ 2)] in
/-- `Fr(ζ) = ζ^q = ζ⁻¹`. -/
theorem zeta_pow_q (hpq : p ^ gammaP p ∣ q + 1) : zeta hpq ^ q = (zeta hpq)⁻¹ := by
  have h0 : zeta hpq ≠ 0 := (zeta_prim hpq).ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have h1 : zeta hpq ^ (q + 1) = 1 := (zeta_prim hpq).pow_eq_one_iff_dvd _ |>.2 hpq
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h1])

omit [Fact (p ≠ 2)] hq in
theorem p_ne_q (hpq : p ^ gammaP p ∣ q + 1) : p ≠ q := by
  intro h
  have h1 : p ∣ q + 1 := (dvd_pow_self p (gammaP_pos p).ne').trans hpq
  rw [← h] at h1
  have h2 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 h1
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h2)

/-- A primitive `p`-th root of unity in `k` is not in `𝔽_q`, since `p ∤ q - 1`. (Used for
`ω`, `ω⁻¹`, `ω⁻²` in Lemma 4.5(c).) -/
theorem primRoot_not_mem (hpq : p ^ gammaP p ∣ q + 1) {ξ : kF q} (hξ : IsPrimitiveRoot ξ p)
    (d : ZMod q) : ξ ≠ algebraMap (ZMod q) (kF q) d := by
  intro hd
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hp.out.ne_zero
  have hd0 : d ≠ 0 := by rintro rfl; exact hξ0 (by rw [hd, map_zero])
  have h1 : ξ ^ (q - 1) = 1 := by
    rw [hd, ← map_pow, ZMod.pow_card_sub_one_eq_one hd0, map_one]
  have hp1 : p ∣ q - 1 := hξ.pow_eq_one_iff_dvd _ |>.1 h1
  have hp2 : p ∣ q + 1 := (dvd_pow_self p (gammaP_pos p).ne').trans hpq
  have h2 : p ∣ 2 := by
    have := Nat.dvd_sub hp2 hp1
    rwa [show q + 1 - (q - 1) = 2 by have := hq.out.two_le; omega] at this
  have := Nat.le_of_dvd (by norm_num) h2
  have hne : p ≠ 2 := Fact.out
  have := hp.out.two_le
  omega

/-- `ω = ζ^(p^(β-1)) ∉ 𝔽_q`. -/
theorem omg_not_mem (hpq : p ^ gammaP p ∣ q + 1) (d : ZMod q) :
    omg p (zeta hpq) ≠ algebraMap (ZMod q) (kF q) d :=
  primRoot_not_mem hpq (omg_isPrimitiveRoot (zeta_prim hpq)) d

end OddIso

end
