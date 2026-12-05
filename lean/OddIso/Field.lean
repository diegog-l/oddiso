module

public import OddIso.GroupP

@[expose] public section

/-!
# The field `k = 𝔽_{q^f}` and the root of unity `ζ` (§6 of the paper)

Let `p`, `q` be distinct odd primes and `γ` (the class `GammaP p`) with
`p^(γ - e) ∤ q - 1` (`eq:gamma`; true for `γ = e + 1 + val_p(q - 1)`). Then:
* `f = ord_{p^γ}(q)` (`fOrd`) is positive, `k = GaloisField q f` (`kF`) has `q^f` elements;
* `p^γ ∣ q^f - 1 = |kˣ|`, so `k` contains a primitive `p^γ`-th root of unity `ζ` (`zeta`);
* `2 ≠ 0` in `k`, `p ≠ 0` in `k`;
* `k = 𝔽_q[ζ]`: every element of `k` is a polynomial in `ζ` over `𝔽_q` (`exists_aeval_zeta`);
* a root of the minimal polynomial of `ζ` is some `ζ^(q^m)` (`exists_pow_q_of_minpoly`);
* a root of unity of order `p^(γ-e)` (or `p^(γ - e)`-th power of a primitive one) is not in
  `𝔽_q` (`not_mem_of_order`).
-/

noncomputable section

namespace OddIso

/-- The hypotheses on `q` (relative to `p` and `γ`) used in Sections 6–8. -/
structure QHyp (p q : ℕ) [GammaP p] : Prop where
  ne : p ≠ q
  odd : q ≠ 2
  gam : ¬ p ^ (gammaP p - tauP p) ∣ q - 1

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {q : ℕ} [hq : Fact q.Prime]

variable (p q) in
/-- `f`, the multiplicative order of `q` modulo `p^γ`. -/
def fOrd : ℕ := orderOf (q : ZMod (p ^ gammaP p))

variable (p q) in
/-- `k = 𝔽_{q^f}`. -/
abbrev kF : Type := GaloisField q (fOrd p q)

omit [Fact (p ≠ 2)] in
theorem isUnit_q (hpq : p ≠ q) : IsUnit (q : ZMod (p ^ gammaP p)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq.out hp.out).2 hpq.symm))

omit [Fact (p ≠ 2)] in
theorem fOrd_pos (hpq : p ≠ q) : 0 < fOrd p q := by
  unfold fOrd
  rw [← (isUnit_q (p := p) hpq).unit_spec, orderOf_units]
  exact (isOfFinOrder_of_finite _).orderOf_pos

omit [Fact (p ≠ 2)] in
theorem card_kF (hpq : p ≠ q) : Nat.card (kF p q) = q ^ fOrd p q :=
  GaloisField.card q _ (fOrd_pos hpq).ne'

omit [Fact (p ≠ 2)] in
theorem pow_gammaP_dvd (hpq : p ≠ q) : p ^ gammaP p ∣ q ^ fOrd p q - 1 := by
  have h : (q : ZMod (p ^ gammaP p)) ^ fOrd p q = 1 := pow_orderOf_eq_one _
  have h1 : 1 ≤ q ^ fOrd p q := Nat.one_le_pow _ _ hq.out.pos
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, h, Nat.cast_one,
    sub_self]

omit [Fact (p ≠ 2)] in
theorem pow_gammaP_dvd_card_units (hpq : p ≠ q) : p ^ gammaP p ∣ Nat.card (kF p q)ˣ := by
  rw [Nat.card_units, card_kF hpq]
  exact pow_gammaP_dvd hpq

omit [Fact (p ≠ 2)] in
theorem exists_zeta (hpq : p ≠ q) : ∃ ζ : kF p q, IsPrimitiveRoot ζ (p ^ gammaP p) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (kF p q)ˣ)
  have hd := pow_gammaP_dvd_card_units (p := p) hpq
  have hpos : 0 < Nat.card (kF p q)ˣ := Nat.card_pos
  refine ⟨((g ^ (Nat.card (kF p q)ˣ / p ^ gammaP p) : (kF p q)ˣ) : kF p q), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have h := orderOf_pow_orderOf_div (x := g) (n := p ^ gammaP p) (by rw [hg]; exact hpos.ne')
    (by rw [hg]; exact hd)
  rw [hg] at h
  have := IsPrimitiveRoot.orderOf (g ^ (Nat.card (kF p q)ˣ / p ^ gammaP p))
  rwa [h] at this

variable (p q) in
/-- A fixed primitive `p^γ`-th root of unity `ζ ∈ k`. -/
def zeta (hpq : p ≠ q) : kF p q := (exists_zeta hpq).choose

omit [Fact (p ≠ 2)] in
theorem zeta_prim (hpq : p ≠ q) : IsPrimitiveRoot (zeta p q hpq) (p ^ gammaP p) :=
  (exists_zeta hpq).choose_spec

omit [Fact (p ≠ 2)] in
theorem finrank_kF (hpq : p ≠ q) : Module.finrank (ZMod q) (kF p q) = fOrd p q :=
  GaloisField.finrank q (fOrd_pos hpq).ne'

omit [Fact (p ≠ 2)] in
theorem zeta_ne_zero (hpq : p ≠ q) : zeta p q hpq ≠ 0 :=
  (zeta_prim hpq).ne_zero (pow_ne_zero _ hp.out.ne_zero)

omit [Fact (p ≠ 2)] in
/-- If `ζ^(q^d) = ζ` then `f ∣ d`. -/
theorem fOrd_dvd_of_zeta_pow (hpq : p ≠ q) {d : ℕ} (h : zeta p q hpq ^ q ^ d = zeta p q hpq) :
    fOrd p q ∣ d := by
  have h1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ hq.out.pos
  have h2 : zeta p q hpq ^ (q ^ d - 1) = 1 := by
    have h0 := zeta_ne_zero (p := p) hpq
    have e : zeta p q hpq ^ (q ^ d - 1) * zeta p q hpq = zeta p q hpq := by
      rw [← pow_succ, Nat.sub_add_cancel h1, h]
    exact mul_right_cancel₀ h0 (e.trans (one_mul _).symm)
  have h3 : p ^ gammaP p ∣ q ^ d - 1 := (zeta_prim hpq).pow_eq_one_iff_dvd _ |>.1 h2
  unfold fOrd
  apply orderOf_dvd_of_pow_eq_one
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1] at h3
  rw [← Nat.cast_pow]
  exact sub_eq_zero.1 (by simpa using h3)

omit [Fact (p ≠ 2)] in
/-- `ζ^(q^m)` depends only on `m mod f`; in particular `ζ^(q^f) = ζ`. -/
theorem zeta_pow_q_pow_fOrd (hpq : p ≠ q) : zeta p q hpq ^ q ^ fOrd p q = zeta p q hpq := by
  have hd := pow_gammaP_dvd (p := p) hpq
  have h1 : 1 ≤ q ^ fOrd p q := Nat.one_le_pow _ _ hq.out.pos
  have h2 : zeta p q hpq ^ (q ^ fOrd p q - 1) = 1 :=
    (zeta_prim hpq).pow_eq_one_iff_dvd _ |>.2 hd
  calc zeta p q hpq ^ q ^ fOrd p q = zeta p q hpq ^ (q ^ fOrd p q - 1) * zeta p q hpq := by
        rw [← pow_succ, Nat.sub_add_cancel h1]
    _ = _ := by rw [h2, one_mul]

omit [Fact (p ≠ 2)] in
/-- `k = 𝔽_q(ζ)`. -/
theorem adjoin_zeta_eq_top (hpq : p ≠ q) :
    IntermediateField.adjoin (ZMod q) {zeta p q hpq} = ⊤ := by
  set F := IntermediateField.adjoin (ZMod q) {zeta p q hpq} with hF
  have hle : Module.finrank (ZMod q) F ≤ fOrd p q :=
    (IntermediateField.finrank_le_of_le_right le_top).trans_eq
      (IntermediateField.finrank_top'.trans (finrank_kF hpq))
  have hge : fOrd p q ≤ Module.finrank (ZMod q) F := by
    have hpos : 0 < Module.finrank (ZMod q) F := Module.finrank_pos
    apply Nat.le_of_dvd hpos
    apply fOrd_dvd_of_zeta_pow hpq
    have hmem : zeta p q hpq ∈ F := IntermediateField.mem_adjoin_simple_self _ _
    have := Fintype.ofFinite F
    have hcard : Fintype.card F = q ^ Module.finrank (ZMod q) F := by
      rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card]
    have e := FiniteField.pow_card (⟨zeta p q hpq, hmem⟩ : F)
    rw [hcard] at e
    exact congrArg Subtype.val e
  apply IntermediateField.eq_of_le_of_finrank_eq le_top
  rw [IntermediateField.finrank_top']
  exact (le_antisymm hle hge).trans (finrank_kF hpq).symm

omit [Fact (p ≠ 2)] in
/-- `k = 𝔽_q[ζ]`: every element of `k` is a polynomial in `ζ` over `𝔽_q`. -/
theorem exists_aeval_zeta (hpq : p ≠ q) (x : kF p q) :
    ∃ g : Polynomial (ZMod q), Polynomial.aeval (zeta p q hpq) g = x := by
  have hint : IsIntegral (ZMod q) (zeta p q hpq) := Algebra.IsIntegral.isIntegral _
  have hx : x ∈ (IntermediateField.adjoin (ZMod q) {zeta p q hpq}).toSubalgebra := by
    rw [adjoin_zeta_eq_top]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨g, hg⟩ := hx
  exact ⟨g, hg⟩

omit [Fact (p ≠ 2)] in
/-- A root in `k` of the minimal polynomial of `ζ` over `𝔽_q` is a Frobenius conjugate
`ζ^(q^m)` of `ζ`. -/
theorem exists_pow_q_of_minpoly (hpq : p ≠ q) {lam : kF p q}
    (h : Polynomial.aeval lam (minpoly (ZMod q) (zeta p q hpq)) = 0) :
    ∃ m : ℕ, lam = zeta p q hpq ^ q ^ m := by
  have hint : IsIntegral (ZMod q) (zeta p q hpq) := Algebra.IsIntegral.isIntegral _
  have he : minpoly (ZMod q) (zeta p q hpq) = minpoly (ZMod q) lam :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h (minpoly.monic hint)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ZMod q) (E := kF p q)).1 he.symm
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod q) (kF p q)).2 σ
  refine ⟨n.val, ?_⟩
  rw [← hσ, ← hn]
  dsimp only
  rw [AlgEquiv.smul_def, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

omit hp [GammaP p] [Fact (p ≠ 2)] in
theorem two_ne_zero_kF (n : ℕ) (hq2 : q ≠ 2) : (2 : GaloisField q n) ≠ 0 := by
  have h : ((2 : ℕ) : GaloisField q n) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (GaloisField q n) q]
    intro hd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 hd)
  exact_mod_cast h

omit [GammaP p] [Fact (p ≠ 2)] in
theorem p_ne_zero_kF (n : ℕ) (hpq : p ≠ q) : (p : GaloisField q n) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (GaloisField q n) q]
  intro hd
  exact hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).1 hd).symm

omit hp [GammaP p] [Fact (p ≠ 2)] in
/-- An element `x` of a field of characteristic `q` with `x ^ q = x` lies in `𝔽_q`. -/
theorem mem_range_of_pow_q {K : Type} [Field K] [Algebra (ZMod q) K] {x : K} (hx : x ^ q = x) :
    ∃ d : ZMod q, algebraMap (ZMod q) K d = x := by
  classical
  by_contra hne
  push_neg at hne
  set P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hq1 : 1 < q := hq.out.one_lt
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
  have hroot : ∀ y : K, y ^ q = y → y ∈ P.roots.toFinset := fun y hy => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, hy]
  let S : Finset K := insert x (Finset.univ.image (algebraMap (ZMod q) K))
  have hS : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hroot _ hx
    · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hy
      exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hcard : S.card = q + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      (algebraMap (ZMod q) K).injective, Finset.card_univ, ZMod.card]
    intro hmem
    obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hmem
    exact hne d hd
  have h1 := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' P))
  rw [hcard, Polynomial.natDegree_X_pow_sub_X hq1] at h1
  omega

omit hp [GammaP p] [Fact (p ≠ 2)] in
theorem pow_q_eq_of_mem {K : Type} [Field K] [Algebra (ZMod q) K] (d : ZMod q) :
    (algebraMap (ZMod q) K d) ^ q = algebraMap (ZMod q) K d := by
  rw [← map_pow, ZMod.pow_card]

/-- `(eq:gamma)` in the form used in Lemma 6.5(c): a root of unity of order `p^(γ - e)`
in a field of characteristic `q` is not in `𝔽_q`. -/
theorem not_mem_of_order (h : QHyp p q) {K : Type} [Field K] [Algebra (ZMod q) K] {lam : K}
    (hlam : IsPrimitiveRoot lam (p ^ (gammaP p - tauP p))) (d : ZMod q) :
    lam ≠ algebraMap (ZMod q) K d := by
  intro hd
  have h0 : lam ≠ 0 := hlam.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have hd0 : d ≠ 0 := by rintro rfl; exact h0 (by rw [hd, map_zero])
  have h1 : lam ^ (q - 1) = 1 := by
    rw [hd, ← map_pow, ZMod.pow_card_sub_one_eq_one hd0, map_one]
  exact h.gam ((hlam.pow_eq_one_iff_dvd _).1 h1)

/-! ### The generator `η` of `kˣ` and the count in Theorem 7.7 -/

omit [Fact (p ≠ 2)] in
theorem exists_eta (hpq : p ≠ q) :
    ∃ η : kF p q, η ≠ 0 ∧ orderOf η = q ^ fOrd p q - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (kF p q)ˣ)
  refine ⟨(g : kF p q), g.ne_zero, ?_⟩
  rw [orderOf_units, hg, Nat.card_units, card_kF hpq]

variable (p q) in
/-- A fixed generator `η` of the cyclic group `kˣ` (Theorem 7.7). -/
def eta (hpq : p ≠ q) : kF p q := (exists_eta hpq).choose

omit [Fact (p ≠ 2)] in
theorem eta_ne_zero (hpq : p ≠ q) : eta p q hpq ≠ 0 := (exists_eta hpq).choose_spec.1

omit [Fact (p ≠ 2)] in
theorem orderOf_eta (hpq : p ≠ q) : orderOf (eta p q hpq) = q ^ fOrd p q - 1 :=
  (exists_eta hpq).choose_spec.2

omit hp [GammaP p] [Fact (p ≠ 2)] in
/-- Auxiliary to `not_dvd_p_mul`: the case `2j ≤ f`. -/
theorem not_dvd_p_mul_aux {p q f j : ℕ} (hq2 : 2 ≤ q) (hp2 : p ^ 2 ∣ q ^ f - 1) (hj0 : 0 < j)
    (hjf : 2 * j ≤ f) : ¬ (q ^ f - 1 ∣ p * (q ^ j - 1)) := by
  intro h
  have hqj : 2 ≤ q ^ j := le_trans hq2 (Nat.le_self_pow hj0.ne' q)
  set B := q ^ j - 1 with hB
  have hB1 : 1 ≤ B := by omega
  have hpB : 0 < p * B := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0
      rw [zero_pow two_ne_zero, zero_dvd_iff] at hp2
      have : q ^ f ≥ q ^ (2 * j) := Nat.pow_le_pow_right (by omega) hjf
      have : q ^ (2 * j) ≥ 4 := by rw [pow_mul']; nlinarith
      omega
    · exact Nat.mul_pos h0 hB1
  have hle := Nat.le_of_dvd hpB h
  have h2j : q ^ (2 * j) ≤ q ^ f := Nat.pow_le_pow_right (by omega) hjf
  have hsq : q ^ (2 * j) = (B + 1) * (B + 1) := by
    rw [pow_mul', sq, hB, Nat.sub_add_cancel (by omega)]
  -- `B (B + 2) ≤ p B`, so `B + 2 ≤ p`
  have h1 : B * (B + 2) ≤ p * B := by
    have : B * (B + 2) = q ^ (2 * j) - 1 := by rw [hsq]; ring_nf; omega
    omega
  have h2 : B + 2 ≤ p := by
    have : B * (B + 2) ≤ B * p := by rw [mul_comm B p]; exact h1
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- `p ∣ B`
  have h3 : p ^ 2 ∣ p * B := hp2.trans h
  have hp0 : 0 < p := by omega
  have h4 : p ∣ B := by
    rw [sq] at h3
    exact Nat.dvd_of_mul_dvd_mul_left hp0 h3
  have := Nat.le_of_dvd (by omega) h4
  omega

omit hp [GammaP p] [Fact (p ≠ 2)] in
/-- The count at the end of Theorem 7.7: if `p² ∣ q^f - 1` and `0 < j < f`, then
`q^f - 1 ∤ p (q^j - 1)`. -/
theorem not_dvd_p_mul {p q f j : ℕ} (hq2 : 2 ≤ q) (hp2 : p ^ 2 ∣ q ^ f - 1) (hj0 : 0 < j)
    (hjf : j < f) : ¬ (q ^ f - 1 ∣ p * (q ^ j - 1)) := by
  intro h
  by_cases hj : 2 * j ≤ f
  · exact not_dvd_p_mul_aux hq2 hp2 hj0 hj h
  · -- reflect `j ↦ f - j`
    apply not_dvd_p_mul_aux hq2 hp2 (j := f - j) (by omega) (by omega)
    have hcop : Nat.Coprime (q ^ f - 1) (q ^ j) := by
      apply Nat.Coprime.pow_right
      have hqf : 1 ≤ q ^ f := Nat.one_le_pow _ _ (by omega)
      have h1 : Nat.gcd (q ^ f - 1) q ∣ q ^ f :=
        (Nat.gcd_dvd_right _ _).trans (dvd_pow_self q (by omega))
      have h2 : Nat.gcd (q ^ f - 1) q ∣ q ^ f - 1 := Nat.gcd_dvd_left _ _
      have h1' : Nat.gcd (q ^ f - 1) q ∣ q ^ f - 1 + 1 := by rwa [Nat.sub_add_cancel hqf]
      exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1')
    have hqj : 1 ≤ q ^ j := Nat.one_le_pow _ _ (by omega)
    have hqfj : 1 ≤ q ^ (f - j) := Nat.one_le_pow _ _ (by omega)
    have key : q ^ j * (p * (q ^ (f - j) - 1)) + p * (q ^ j - 1) = p * (q ^ f - 1) := by
      have e : q ^ j * q ^ (f - j) = q ^ f := by rw [← pow_add, Nat.add_sub_cancel' hjf.le]
      have hqf : q ^ j ≤ q ^ f := Nat.pow_le_pow_right (by omega) hjf.le
      zify [hqj, hqfj, hqf, Nat.one_le_pow f q (by omega)]
      have e' : (q : ℤ) ^ j * (q : ℤ) ^ (f - j) = (q : ℤ) ^ f := by exact_mod_cast e
      linear_combination (p : ℤ) * e'
    have h2 : q ^ f - 1 ∣ q ^ j * (p * (q ^ (f - j) - 1)) := by
      have h3 : q ^ f - 1 ∣ q ^ j * (p * (q ^ (f - j) - 1)) + p * (q ^ j - 1) := by
        rw [key]; exact dvd_mul_left _ _
      exact (Nat.dvd_add_left h).1 h3
    exact hcop.dvd_of_dvd_mul_left h2

end OddIso

end
