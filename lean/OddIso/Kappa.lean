module

public import OddIso.XY
public import OddIso.GroupZ

@[expose] public section

/-!
# §4.4: `κ`, `d`, Lemma 4.7(a), (b), (d), and `⟨Q, S, d⟩ ≅ Y`

Generic in `Q` and the action `act` (as `XY.lean`).

* the idempotents `ε_{Z_i}`, `ε_Z`, `f_i = ε_{Z_i} - ε_Z` of `ℚX`; `ε_{Z₀}` and the `p`
  idempotents `f_i` (`i ≠ 0`) are orthogonal with sum `1` (`idem_sum`, from `sum_lines`);
* `κ = ε_{Z₀} + Σ_{i ≠ 0} f_i n_i` and Lemma 4.7(a) (`lem_Y_a`):
  `κ^p = 1`, `aug κ = 1`, `κ` commutes with `Q` and `s`, `κ⁻¹ x κ = v x v⁻¹`;
* `yHom : Y = Q ⋊_σ P → (ℚX)ˣ`, injective (`yHom_injective`) with range
  `Yunits = ⟨Q, S, d⟩`, `d = κ s` (`yHom_range`); hence `Yunits ≅ Y` (`Yunits_equiv`).

Route (as in `diegog-l/odd-iso-lean`, `Proof/S4Kappa.lean`, `Proof/S4Y.lean`): put
`ζ₀ = vκ`. It commutes with `P` and `ζ₀^p = 1`, so `x ↦ ζ₀^{φ(x)} x` is a homomorphism
`P → (ℚX)ˣ`; conjugation by it acts on `Q` as `σ(x̄)`. This gives `yHom` by the universal
property of `Q ⋊_σ P`, and `yHom (v⁻¹ s) = κ s = d`.

Lemma 4.7(b) is implicit in `Yunits_equiv` (`d` is the image of `v⁻¹s`). Lemma 4.7(c) is
**not** proved here. The old formalization proved the parts it needs later, and they are
M6/M7 obligations: the `ℚ`-linear independence of `Yunits` (old `S5PropPhi`,
`Yunits_linearIndependent`) and the `ℓ`-local integrality of `κ` (old `S6Global`, where
`9 • κ ∈ ℤX` becomes `p² • κ ∈ ℤX`).

Conventions: see `XY.lean`. All formulas here are stated and checked in Lean's convention.
-/

noncomputable section

namespace OddIso

open scoped commutatorElement

namespace XY

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {Qg : Type} [Group Qg] [Finite Qg]
  (act : Pbar p →* MulAut Qg)

/-- `ℚX`. -/
abbrev QXG : Type := MonoidAlgebra ℚ (XG p act)

/-- `P ≤ X`. -/
def inP : P p →* XG p act := SemidirectProduct.inr

local notation "ofX" => MonoidAlgebra.of ℚ (XG p act)

/-- The augmentation `ℚX → ℚ`. -/
def augX : QXG p act →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ (XG p act) 1

/-! ### Inputs from §3 -/

omit [Finite Qg] in
/-- An element of `Z(P) ∩ N` is central in `X`. -/
theorem inP_central {z : P p} (hzN : z ∈ N p) (hzC : z ∈ Subgroup.center (P p))
    (g : XG p act) : inP p act z * g = g * inP p act z := by
  have hact : (act.comp (QuotientGroup.mk' (N p))) z = 1 := by
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hzN,
      map_one]
  have hc : z * g.right = g.right * z := (Subgroup.mem_center_iff.mp hzC g.right).symm
  refine SemidirectProduct.ext ?_ ?_
  · simp only [inP, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, one_mul, map_one, mul_one]
    rw [hact, MulAut.one_apply]
  · simp only [inP, SemidirectProduct.mul_right, SemidirectProduct.right_inr, hc]

omit [Finite Qg] in
theorem Z_le_center_X : (Z p).map (inP p act) ≤ Subgroup.center (XG p act) := by
  rintro _ ⟨z, hz, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun g =>
    (inP_central p act (Z_le_N p hz) (Z_le_center p hz) g).symm

omit [Finite Qg] in
theorem Zi_le_center_X (i : Option (ZMod p)) :
    (Zi p i).map (inP p act) ≤ Subgroup.center (XG p act) :=
  (Subgroup.map_mono (Zi_le_Z p i)).trans (Z_le_center_X p act)

omit [Finite Qg] in
/-- From Prop. 3.2(b): `v x v⁻¹ = x z₀^k`. -/
theorem conj_v (x : P p) : ∃ k : ℕ, v p * x * (v p)⁻¹ = x * z₀ p ^ k :=
  ⟨_, by rw [← comm_v p x⁻¹, commutatorElement_def, inv_inv]; group⟩

omit [Finite Qg] in
/-- From Prop. 3.2(c): `n_i ∈ N`, `n_i^p = 1`, `n_i s = s n_i`, `n_i v = v n_i`. -/
theorem ni_props (i : Option (ZMod p)) :
    ni p i ∈ N p ∧ ni p i ^ p = 1 ∧ ni p i * s p = s p * ni p i ∧ ni p i * v p = v p * ni p i := by
  obtain ⟨β, hβ⟩ := ni_mem p i
  refine ⟨?_, ni_pow_p p i, commutatorElement_eq_one_iff_mul_comm.mp (comm_ni_s p i), ?_⟩
  · rw [hβ]; exact Subgroup.subset_closure (Or.inl ⟨β, rfl⟩)
  · rw [hβ, v, ← ofA_add, ← ofA_add, add_comm]

omit [Finite Qg] in
/-- From Prop. 3.2(c): `n_i⁻¹ x n_i ∈ v x v⁻¹ Z_i`. -/
theorem conj_ni (i : Option (ZMod p)) (x : P p) :
    ∃ z ∈ Zi p i, (ni p i)⁻¹ * x * ni p i = v p * x * (v p)⁻¹ * z := by
  set c := ⁅ti p i, x⁆ with hc
  have hcZ : c ∈ Zi p i := prop_P_c p i x
  have hcen : ∀ g, c * g = g * c := fun g =>
    (Subgroup.mem_center_iff.mp (Zi_le_center p i hcZ) g).symm
  have h1 : v p * x * (v p)⁻¹ = c * ((ni p i)⁻¹ * x * ni p i) := by
    calc v p * x * (v p)⁻¹ = (ni p i)⁻¹ * c * x * ni p i := by
          rw [hc, commutatorElement_def, show ti p i = ni p i * v p from rfl]; group
      _ = c * ((ni p i)⁻¹ * x * ni p i) := by rw [← hcen (ni p i)⁻¹]; group
  refine ⟨c⁻¹, inv_mem hcZ, ?_⟩
  rw [h1, hcen ((ni p i)⁻¹ * x * ni p i)]
  group

/-! ### The idempotents -/

/-- `ε_{Z_i}`. -/
def epsZi (i : Option (ZMod p)) : QXG p act := epsIdem ((Zi p i).map (inP p act))

/-- `ε_Z`. -/
def epsZ : QXG p act := epsIdem ((Z p).map (inP p act))

/-- `f_i = ε_{Z_i} - ε_Z`. -/
def fi (i : Option (ZMod p)) : QXG p act := epsZi p act i - epsZ p act

/-- `I \ {0}`. -/
abbrev Iκ : Finset (Option (ZMod p)) := Finset.univ.erase (some 0)

/-- `κ = ε_{Z₀} + Σ_{i ≠ 0} f_i n_i`. -/
def kappa : QXG p act :=
  epsZi p act (some 0) + ∑ i ∈ Iκ p, fi p act i * ofX (inP p act (ni p i))

omit [Fact (p ≠ 2)] in
theorem Iκ_ne {i : Option (ZMod p)} (hi : i ∈ Iκ p) : i ≠ some 0 := Finset.ne_of_mem_erase hi

omit [Fact (p ≠ 2)] in
theorem card_Iκ : (Iκ p).card = p := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option,
    ZMod.card, Nat.add_sub_cancel]

/-- `ε_{Z_i} = (1/p) Σ_n z(n · coZ i)`. -/
theorem epsZi_eq (i : Option (ZMod p)) :
    epsZi p act i = (p : ℚ)⁻¹ • ∑ n : ZMod p, ofX (inP p act (zElt p (n • coZ p i))) := by
  rw [epsZi, epsIdem_eq_sum _ (fun n : ZMod p => inP p act (zElt p (n • coZ p i))), ZMod.card]
  · intro n m h
    have h' := zElt_injective p (SemidirectProduct.inr_injective h)
    have h0 : (n - m) • coZ p i = 0 := by rw [sub_smul, h', sub_self]
    exact sub_eq_zero.1 (smul_eq_zero_of_ne p (coZ_ne_zero p i) h0)
  · intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨n, rfl⟩ := (mem_Zi_iff' p i z).1 hz
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, (mem_Zi_iff' p i _).2 ⟨n, rfl⟩, rfl⟩

/-- `ε_Z = (1/p²) Σ_c z(c)`. -/
theorem epsZ_eq :
    epsZ p act = ((p : ℚ) ^ 2)⁻¹ • ∑ c : ZMod p × ZMod p, ofX (inP p act (zElt p c)) := by
  rw [epsZ, epsIdem_eq_sum _ (fun c : ZMod p × ZMod p => inP p act (zElt p c))]
  · simp [ZMod.card, sq]
  · exact fun c c' h => zElt_injective p (SemidirectProduct.inr_injective h)
  · intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_Z_iff p z).1 hz
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, (mem_Z_iff p _).2 ⟨c, rfl⟩, rfl⟩

/-- `Σ_{i ∈ I} ε_{Z_i} = 1 + p ε_Z`. -/
theorem sum_epsZi : ∑ i, epsZi p act i = 1 + (p : ℚ) • epsZ p act := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  simp_rw [epsZi_eq]
  rw [← Finset.smul_sum, sum_lines p (fun c => ofX (inP p act (zElt p c))), epsZ_eq, smul_add,
    zElt_zero, map_one, map_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hp0,
    one_smul, smul_smul]
  congr 2
  field_simp

/-- `ε_{Z₀}` and the `f_i`, `i ≠ 0`, have sum `1`. -/
theorem idem_sum : epsZi p act (some 0) + ∑ i ∈ Iκ p, fi p act i = 1 := by
  have h := sum_epsZi p act
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (some 0))] at h
  simp only [fi, Finset.sum_sub_distrib, Finset.sum_const, card_Iκ]
  rw [← add_sub_assoc, h, ← Nat.cast_smul_eq_nsmul ℚ, add_sub_cancel_right]

theorem epsZi_idem (i : Option (ZMod p)) : epsZi p act i * epsZi p act i = epsZi p act i :=
  epsIdem_idem _

theorem epsZ_idem : epsZ p act * epsZ p act = epsZ p act := epsIdem_idem _

theorem epsZi_central (i : Option (ZMod p)) (a : QXG p act) :
    epsZi p act i * a = a * epsZi p act i :=
  epsIdem_central_of_center _ (Zi_le_center_X p act i) a

theorem epsZi_absorb (i : Option (ZMod p)) {z : P p} (hz : z ∈ Zi p i) :
    epsZi p act i * ofX (inP p act z) = epsZi p act i :=
  epsIdem_mul_of_mem _ (Subgroup.mem_map_of_mem _ hz)

theorem fi_absorb (i : Option (ZMod p)) {z : P p} (hz : z ∈ Zi p i) :
    fi p act i * ofX (inP p act z) = fi p act i := by
  rw [fi, sub_mul, epsZi_absorb p act i hz, epsZ,
    epsIdem_mul_of_mem _ (Subgroup.mem_map_of_mem _ (Zi_le_Z p i hz))]

theorem fi_central (i : Option (ZMod p)) (a : QXG p act) : fi p act i * a = a * fi p act i := by
  rw [fi, sub_mul, mul_sub, epsZi_central, epsZ,
    epsIdem_central_of_center _ (Z_le_center_X p act)]

theorem epsZi_mul_epsZi {i j : Option (ZMod p)} (hij : i ≠ j) :
    epsZi p act i * epsZi p act j = epsZ p act := by
  rw [epsZi, epsZi, epsIdem_mul_sup _ _ (Zi_le_center_X p act i), ← Subgroup.map_sup,
    Zi_sup p hij, epsZ]

theorem epsZi_mul_epsZ (i : Option (ZMod p)) : epsZi p act i * epsZ p act = epsZ p act :=
  epsIdem_mul_of_le_sub _ _ (Subgroup.map_mono (Zi_le_Z p i))

theorem epsZ_mul_epsZi (i : Option (ZMod p)) : epsZ p act * epsZi p act i = epsZ p act :=
  epsIdem_mul_of_ge _ _ (Subgroup.map_mono (Zi_le_Z p i))

theorem aug_epsZi (i : Option (ZMod p)) : augX p act (epsZi p act i) = 1 := aug_epsIdem _

theorem aug_fi (i : Option (ZMod p)) : augX p act (fi p act i) = 0 := by
  rw [fi, map_sub, aug_epsZi]
  erw [aug_epsIdem]
  exact sub_self 1

theorem idem_orth {i j : Option (ZMod p)} (hij : i ≠ j) :
    fi p act i * fi p act j = 0 := by
  simp only [fi, sub_mul, mul_sub, epsZi_mul_epsZi p act hij, epsZi_mul_epsZ, epsZ_mul_epsZi,
    epsZ_idem, sub_self]

theorem idem_orth0 {i : Option (ZMod p)} (hi : i ≠ some 0) :
    epsZi p act (some 0) * fi p act i = 0 := by
  rw [fi, mul_sub, epsZi_mul_epsZi p act (Ne.symm hi), epsZi_mul_epsZ, sub_self]

theorem fi_idem (i : Option (ZMod p)) : fi p act i * fi p act i = fi p act i := by
  simp only [fi, sub_mul, mul_sub, epsZi_idem, epsZi_mul_epsZ, epsZ_mul_epsZi, epsZ_idem]
  abel

/-! ### Lemma 4.7(a) -/

omit [Finite Qg] in
/-- `n ∈ N` commutes with `Q` in `X`. -/
theorem inP_comm_inl {n : P p} (hn : n ∈ N p) (q : Qg) :
    ofX (inP p act n) * ofX (SemidirectProduct.inl q) =
      ofX (SemidirectProduct.inl q) * ofX (inP p act n) := by
  rw [← map_mul, ← map_mul]
  congr 1
  have h1 : QuotientGroup.mk' (N p) n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
  have h1' : ((n : P p) : Pbar p) = 1 := h1
  refine SemidirectProduct.ext ?_ ?_
  · simp [inP, h1']
  · simp [inP]

theorem kappa_mul_eps0 : kappa p act * epsZi p act (some 0) = epsZi p act (some 0) := by
  rw [kappa, add_mul, epsZi_idem, Finset.sum_mul]
  conv_rhs => rw [← add_zero (epsZi p act (some 0))]
  congr 1
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_assoc, ← epsZi_central, ← mul_assoc, fi_central p act i (epsZi p act (some 0)),
    idem_orth0 p act (Iκ_ne p hi), zero_mul]

theorem kappa_mul_fi {i : Option (ZMod p)} (hi : i ∈ Iκ p) :
    kappa p act * fi p act i = fi p act i * ofX (inP p act (ni p i)) := by
  rw [kappa, add_mul, idem_orth0 p act (Iκ_ne p hi), zero_add, Finset.sum_mul]
  have hterm : ∀ j, fi p act j * ofX (inP p act (ni p j)) * fi p act i =
      fi p act j * fi p act i * ofX (inP p act (ni p j)) := by
    intro j; rw [mul_assoc, ← fi_central p act i, ← mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · rw [fi_idem]
  · intro j hj hji
    rw [idem_orth p act hji, zero_mul]
  · intro h; exact absurd hi h

/-- `a = ε₀ a + Σ_{i ≠ 0} f_i a`. -/
theorem split_pieces (a : QXG p act) :
    a = epsZi p act (some 0) * a + ∑ i ∈ Iκ p, fi p act i * a := by
  rw [← Finset.sum_mul, ← add_mul, idem_sum, one_mul]

theorem eq_of_pieces {a b : QXG p act}
    (h0 : epsZi p act (some 0) * a = epsZi p act (some 0) * b)
    (hi : ∀ i ∈ Iκ p, fi p act i * a = fi p act i * b) : a = b := by
  rw [split_pieces p act a, split_pieces p act b, h0]
  congr 1
  exact Finset.sum_congr rfl hi

theorem fi_mul_kappa {i : Option (ZMod p)} (hi : i ∈ Iκ p) :
    fi p act i * kappa p act = fi p act i * ofX (inP p act (ni p i)) := by
  rw [fi_central p act i (kappa p act), kappa_mul_fi p act hi]

theorem eps0_mul_kappa : epsZi p act (some 0) * kappa p act = epsZi p act (some 0) := by
  rw [epsZi_central, kappa_mul_eps0]

theorem kpow_fi {i : Option (ZMod p)} (hi : i ∈ Iκ p) (k : ℕ) :
    kappa p act ^ k * fi p act i = fi p act i * ofX (inP p act (ni p i ^ k)) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul, map_one, map_one, mul_one]
  | succ k ih =>
    rw [pow_succ (kappa p act) k, mul_assoc, kappa_mul_fi p act hi, ← mul_assoc, ih, mul_assoc,
      ← map_mul, ← map_mul, ← pow_succ]

theorem kpow_eps (k : ℕ) : kappa p act ^ k * epsZi p act (some 0) = epsZi p act (some 0) := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ (kappa p act) k, mul_assoc, kappa_mul_eps0, ih]

/-- Lemma 4.7(a) (`lem:Y`). -/
theorem lem_Y_a :
    kappa p act ^ p = 1 ∧ augX p act (kappa p act) = 1 ∧
    (∀ q : Qg, kappa p act * ofX (SemidirectProduct.inl q) =
      ofX (SemidirectProduct.inl q) * kappa p act) ∧
    kappa p act * ofX (inP p act (s p)) = ofX (inP p act (s p)) * kappa p act ∧
    (∀ x : P p, kappa p act ^ (p - 1) * ofX (inP p act x) * kappa p act =
      ofX (inP p act (v p * x * (v p)⁻¹))) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hkp : kappa p act ^ p = 1 := by
    have hkf : ∀ i ∈ Iκ p, kappa p act ^ p * fi p act i = fi p act i := by
      intro i hi
      rw [kpow_fi p act hi p, (ni_props p i).2.1, map_one, map_one, mul_one]
    calc kappa p act ^ p = kappa p act ^ p * 1 := (mul_one _).symm
      _ = kappa p act ^ p * (epsZi p act (some 0) * 1 + ∑ i ∈ Iκ p, fi p act i * 1) := by
          rw [← split_pieces]
      _ = epsZi p act (some 0) + ∑ i ∈ Iκ p, fi p act i := by
          simp only [mul_one, mul_add, Finset.mul_sum, kpow_eps]
          congr 1
          exact Finset.sum_congr rfl hkf
      _ = 1 := idem_sum p act
  have haug : augX p act (kappa p act) = 1 := by
    simp only [kappa, map_add, map_sum, map_mul, aug_epsZi, aug_fi, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hQ : ∀ q : Qg, kappa p act * ofX (SemidirectProduct.inl q) =
      ofX (SemidirectProduct.inl q) * kappa p act := by
    intro q
    simp only [kappa, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact epsZi_central _ _ _ _
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, inP_comm_inl p act (ni_props p i).1 q, ← mul_assoc, fi_central,
        mul_assoc]
  have hs : kappa p act * ofX (inP p act (s p)) = ofX (inP p act (s p)) * kappa p act := by
    simp only [kappa, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact epsZi_central _ _ _ _
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : ofX (inP p act (ni p i)) * ofX (inP p act (s p)) =
          ofX (inP p act (s p)) * ofX (inP p act (ni p i)) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (ni_props p i).2.2.1]
      rw [mul_assoc, hcomm, ← mul_assoc, fi_central, mul_assoc]
  have hconj : ∀ x : P p, kappa p act ^ (p - 1) * ofX (inP p act x) * kappa p act =
      ofX (inP p act (v p * x * (v p)⁻¹)) := by
    intro x
    apply eq_of_pieces
    · obtain ⟨k, hk⟩ := conj_v p x
      have hL : epsZi p act (some 0) * (kappa p act ^ (p - 1) * ofX (inP p act x) * kappa p act) =
          ofX (inP p act x) * epsZi p act (some 0) := by
        calc epsZi p act (some 0) * (kappa p act ^ (p - 1) * ofX (inP p act x) * kappa p act)
            = epsZi p act (some 0) * kappa p act ^ (p - 1) * ofX (inP p act x) * kappa p act := by
              simp only [mul_assoc]
          _ = epsZi p act (some 0) * ofX (inP p act x) * kappa p act := by
              rw [epsZi_central p act _ (kappa p act ^ (p - 1)), kpow_eps]
          _ = ofX (inP p act x) * (epsZi p act (some 0) * kappa p act) := by
              rw [epsZi_central p act _ (ofX (inP p act x)), mul_assoc]
          _ = ofX (inP p act x) * epsZi p act (some 0) := by rw [eps0_mul_kappa]
      have hR : epsZi p act (some 0) * ofX (inP p act (v p * x * (v p)⁻¹)) =
          ofX (inP p act x) * epsZi p act (some 0) := by
        rw [hk, map_mul, map_mul, ← mul_assoc, epsZi_central, mul_assoc,
          epsZi_absorb p act (some 0) (Subgroup.pow_mem _ (by simp [Zi, Subgroup.mem_zpowers]) k)]
      rw [hL, hR]
    · intro i hi
      obtain ⟨z, hz, hzx⟩ := conj_ni p i x
      have hn2 : ni p i ^ (p - 1) = (ni p i)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, hp1, (ni_props p i).2.1]
      have hL : fi p act i * (kappa p act ^ (p - 1) * ofX (inP p act x) * kappa p act) =
          fi p act i * ofX (inP p act ((ni p i)⁻¹ * x * ni p i)) := by
        set N2 := ofX (inP p act (ni p i ^ (p - 1)))
        set Xx := ofX (inP p act x)
        calc fi p act i * (kappa p act ^ (p - 1) * Xx * kappa p act)
            = fi p act i * kappa p act ^ (p - 1) * Xx * kappa p act := by simp only [mul_assoc]
          _ = fi p act i * N2 * Xx * kappa p act := by
              rw [fi_central p act i (kappa p act ^ (p - 1)), kpow_fi p act hi]
          _ = N2 * Xx * (fi p act i * kappa p act) := by
              rw [fi_central p act i N2, mul_assoc N2, fi_central p act i Xx]
              simp only [mul_assoc]
          _ = N2 * Xx * (fi p act i * ofX (inP p act (ni p i))) := by rw [fi_mul_kappa p act hi]
          _ = fi p act i * (N2 * Xx * ofX (inP p act (ni p i))) := by
              rw [← mul_assoc, ← fi_central p act i (N2 * Xx)]; simp only [mul_assoc]
          _ = fi p act i * ofX (inP p act ((ni p i)⁻¹ * x * ni p i)) := by
              rw [← hn2]; simp only [N2, Xx, map_mul]
      have hR : fi p act i * ofX (inP p act (v p * x * (v p)⁻¹)) =
          fi p act i * ofX (inP p act ((ni p i)⁻¹ * x * ni p i)) := by
        set A := ofX (inP p act (v p * x * (v p)⁻¹)) with hA
        have hAz : ofX (inP p act (v p * x * (v p)⁻¹ * z)) = A * ofX (inP p act z) := by
          rw [hA, ← map_mul, ← map_mul]
        rw [hzx, hAz, ← mul_assoc, fi_central p act i A, mul_assoc, fi_absorb p act i hz]
      rw [hL, hR]
  exact ⟨hkp, haug, hQ, hs, hconj⟩

/-! ### `Y → (ℚX)ˣ` -/

/-- `X → (ℚX)ˣ`. -/
def ofU : XG p act →* (QXG p act)ˣ :=
  (Units.map (MonoidAlgebra.of ℚ (XG p act))).comp toUnits.toMonoidHom

omit [Finite Qg] in
theorem ofU_val (x : XG p act) : ((ofU p act x : (QXG p act)ˣ) : QXG p act) = ofX x := rfl

/-- `κ` as a unit, with inverse `κ^(p-1)`. -/
def kappaU : (QXG p act)ˣ :=
  ⟨kappa p act, kappa p act ^ (p - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]; exact (lem_Y_a p act).1,
    by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]; exact (lem_Y_a p act).1⟩

theorem kappaU_val : ((kappaU p act : (QXG p act)ˣ) : QXG p act) = kappa p act := rfl

theorem kappaU_inv_val :
    (((kappaU p act)⁻¹ : (QXG p act)ˣ) : QXG p act) = kappa p act ^ (p - 1) := rfl

theorem kappaU_conj (x : P p) :
    (kappaU p act)⁻¹ * ofU p act (inP p act x) * kappaU p act =
      ofU p act (inP p act (v p * x * (v p)⁻¹)) :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, ofU_val, ofU_val]; exact (lem_Y_a p act).2.2.2.2 x)

theorem kappaU_comm_v : kappaU p act * ofU p act (inP p act (v p)) =
    ofU p act (inP p act (v p)) * kappaU p act := by
  have h := kappaU_conj p act (v p)
  rw [show v p * v p * (v p)⁻¹ = v p by group] at h
  calc kappaU p act * ofU p act (inP p act (v p))
      = kappaU p act * ((kappaU p act)⁻¹ * ofU p act (inP p act (v p)) * kappaU p act) := by
        rw [h]
    _ = ofU p act (inP p act (v p)) * kappaU p act := by group

/-- `ζ₀ = v κ`. -/
def zeta0 : (QXG p act)ˣ := ofU p act (inP p act (v p)) * kappaU p act

theorem zeta0_val :
    ((zeta0 p act : (QXG p act)ˣ) : QXG p act) = ofX (inP p act (v p)) * kappa p act := rfl

theorem zeta0_comm (x : P p) :
    zeta0 p act * ofU p act (inP p act x) = ofU p act (inP p act x) * zeta0 p act := by
  have h := kappaU_conj p act ((v p)⁻¹ * x * v p)
  rw [show v p * ((v p)⁻¹ * x * v p) * (v p)⁻¹ = x by group, map_mul, map_mul, map_mul, map_mul,
    map_inv, map_inv] at h
  unfold zeta0
  calc ofU p act (inP p act (v p)) * kappaU p act * ofU p act (inP p act x)
      = ofU p act (inP p act (v p)) * kappaU p act * ((kappaU p act)⁻¹ *
          ((ofU p act (inP p act (v p)))⁻¹ * ofU p act (inP p act x) *
            ofU p act (inP p act (v p))) * kappaU p act) := by rw [h]
    _ = ofU p act (inP p act x) * (ofU p act (inP p act (v p)) * kappaU p act) := by group

theorem zeta0_pow_p : zeta0 p act ^ p = 1 := by
  have hk : kappaU p act ^ p = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val]; exact (lem_Y_a p act).1)
  have hv : ofU p act (inP p act (v p)) ^ p = 1 := by
    rw [← map_pow, ← map_pow, v_pow_p, map_one, map_one]
  unfold zeta0
  rw [Commute.mul_pow (kappaU_comm_v p act).symm p, hv, hk, one_mul]

/-- `x ↦ ζ₀^{φ(x)} x`. -/
def f₂ : P p →* (QXG p act)ˣ where
  toFun x := zeta0 p act ^ (Multiplicative.toAdd (phiP p x)).val * ofU p act (inP p act x)
  map_one' := by simp
  map_mul' x y := by
    have hc : ∀ n : ℕ, zeta0 p act ^ n * ofU p act (inP p act x) =
        ofU p act (inP p act x) * zeta0 p act ^ n := fun n =>
      (Commute.pow_left (zeta0_comm p act x) n).eq
    have hpow : ∀ m : ℕ, zeta0 p act ^ m = zeta0 p act ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, zeta0_pow_p, one_pow, one_mul]
    show zeta0 p act ^ (Multiplicative.toAdd (phiP p (x * y))).val * ofU p act (inP p act (x * y)) =
      zeta0 p act ^ (Multiplicative.toAdd (phiP p x)).val * ofU p act (inP p act x) *
        (zeta0 p act ^ (Multiplicative.toAdd (phiP p y)).val * ofU p act (inP p act y))
    rw [map_mul (inP p act), map_mul (ofU p act), map_mul (phiP p), toAdd_mul, ZMod.val_add,
      ← hpow, pow_add]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, hc, mul_assoc]

/-- `q ↦ q`. -/
def f₁ : Qg →* (QXG p act)ˣ := (ofU p act).comp SemidirectProduct.inl

omit [Finite Qg] in
theorem phiP_v : phiP p (v p) = 1 := rfl

omit [Finite Qg] in
theorem phiP_s : phiP p (s p) = Multiplicative.ofAdd 1 := rfl

/-- Conjugation by `f₂ x` acts on `Q` as `σ(x̄)`. -/
theorem f_compat (x : P p) :
    (f₁ p act).comp
        (((act.comp (sigmaBar p).toMonoidHom).comp (QuotientGroup.mk' (N p))) x).toMonoidHom =
      (MulAut.conj (f₂ p act x)).toMonoidHom.comp (f₁ p act) := by
  set n := (Multiplicative.toAdd (phiP p x)).val
  have hκQ : ∀ q : Qg, kappaU p act * f₁ p act q = f₁ p act q * kappaU p act := fun q =>
    Units.ext (by rw [Units.val_mul, Units.val_mul]; exact (lem_Y_a p act).2.2.1 q)
  have hζ : zeta0 p act ^ n = ofU p act (inP p act (v p)) ^ n * kappaU p act ^ n :=
    Commute.mul_pow (kappaU_comm_v p act).symm n
  have hP : ∀ (y : P p) (q : Qg), ofU p act (inP p act y) * f₁ p act q *
      (ofU p act (inP p act y))⁻¹ = f₁ p act (act (QuotientGroup.mk' (N p) y) q) := fun y q => by
    simp only [f₁, MonoidHom.comp_apply, ← map_inv, ← map_mul, inP]
    congr 1
    exact (SemidirectProduct.inl_aut y q).symm
  have hσ : sigmaBar p (QuotientGroup.mk' (N p) x) = QuotientGroup.mk' (N p) (v p ^ n * x) := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, sigmaBar_spec, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_pow]
    exact ((vbar_central p (x : Pbar p)).pow_left n).eq.symm
  refine MonoidHom.ext fun q => ?_
  show f₁ p act (act (sigmaBar p (QuotientGroup.mk' (N p) x)) q) =
    f₂ p act x * f₁ p act q * (f₂ p act x)⁻¹
  rw [hσ, ← hP]
  have hK : Commute (kappaU p act ^ n) (f₁ p act (act (QuotientGroup.mk' (N p) x) q)) :=
    Commute.pow_left (hκQ _) n
  have e1 := hP x q
  have hv : ofU p act (inP p act (v p ^ n * x)) = ofU p act (inP p act (v p)) ^ n *
      ofU p act (inP p act x) := by
    rw [map_mul, map_mul, map_pow, map_pow]
  change _ = (zeta0 p act ^ n * ofU p act (inP p act x)) * f₁ p act q *
    (zeta0 p act ^ n * ofU p act (inP p act x))⁻¹
  rw [hζ, hv]
  calc ofU p act (inP p act (v p)) ^ n * ofU p act (inP p act x) * f₁ p act q *
        (ofU p act (inP p act (v p)) ^ n * ofU p act (inP p act x))⁻¹
      = ofU p act (inP p act (v p)) ^ n *
          (ofU p act (inP p act x) * f₁ p act q * (ofU p act (inP p act x))⁻¹) *
          (ofU p act (inP p act (v p)) ^ n)⁻¹ := by group
    _ = ofU p act (inP p act (v p)) ^ n * (kappaU p act ^ n *
          (ofU p act (inP p act x) * f₁ p act q * (ofU p act (inP p act x))⁻¹) *
          (kappaU p act ^ n)⁻¹) * (ofU p act (inP p act (v p)) ^ n)⁻¹ := by
        rw [e1, hK.eq, mul_inv_cancel_right]
    _ = _ := by group

/-- `Y = Q ⋊_σ P → (ℚX)ˣ`. -/
def yHom : YG p act →* (QXG p act)ˣ := SemidirectProduct.lift (f₁ p act) (f₂ p act) (f_compat p act)

/-- The normal form of `yHom`: `(q, x) ↦ q ζ₀^{φ(x)} x`. -/
theorem yHom_val (y : YG p act) : ((yHom p act y : (QXG p act)ˣ) : QXG p act) =
    ofX (SemidirectProduct.inl y.left) *
      ((zeta0 p act ^ (Multiplicative.toAdd (phiP p y.right)).val : (QXG p act)ˣ) :
        QXG p act) * ofX (inP p act y.right) := by
  show ((f₁ p act y.left * f₂ p act y.right : (QXG p act)ˣ) : QXG p act) = _
  rw [Units.val_mul, mul_assoc]; rfl

instance eps0_normal : ((Zi p (some 0)).map (inP p act)).Normal :=
  normal_of_le_center _ (Zi_le_center_X p act _)

theorem yHom_injective : Function.Injective (yHom p act) := by
  rw [injective_iff_map_eq_one]
  intro y hy
  set n := (Multiplicative.toAdd (phiP p y.right)).val
  set e0 := epsZi p act (some 0)
  have hval : ((yHom p act y : (QXG p act)ˣ) : QXG p act) =
      ofX (SemidirectProduct.inl y.left) * ((zeta0 p act ^ n : (QXG p act)ˣ) : QXG p act) *
        ofX (inP p act y.right) := yHom_val p act y
  have hε : e0 * ofX (SemidirectProduct.inl y.left * inP p act (v p ^ n * y.right)) = e0 := by
    have hmid : ∀ A M B : QXG p act, e0 * (A * M * B) = A * (e0 * M) * B := fun A M B => by
      rw [← mul_assoc, ← mul_assoc, epsZi_central p act _ A]; simp only [mul_assoc]; rfl
    have hζε : ∀ k : ℕ, e0 * ((zeta0 p act ^ k : (QXG p act)ˣ) : QXG p act) =
        e0 * ofX (inP p act (v p)) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : e0 * ((zeta0 p act : (QXG p act)ˣ) : QXG p act) = e0 * ofX (inP p act (v p)) := by
          change e0 * (ofX (inP p act (v p)) * kappa p act) = _
          rw [← mul_assoc, epsZi_central, mul_assoc, eps0_mul_kappa]
        rw [pow_succ (zeta0 p act) k, Units.val_mul, ← mul_assoc, ih,
          epsZi_central p act _ (ofX (inP p act (v p)) ^ k), mul_assoc, h1, ← mul_assoc,
          ← epsZi_central, mul_assoc, ← pow_succ]
    have h1 : ofX (SemidirectProduct.inl y.left) * ((zeta0 p act ^ n : (QXG p act)ˣ) : QXG p act) *
        ofX (inP p act y.right) = 1 := by
      rw [← hval, hy, Units.val_one]
    calc e0 * ofX (SemidirectProduct.inl y.left * inP p act (v p ^ n * y.right))
        = e0 * (ofX (SemidirectProduct.inl y.left) * ofX (inP p act (v p)) ^ n *
            ofX (inP p act y.right)) := by
          simp only [map_mul, map_pow, mul_assoc]
      _ = ofX (SemidirectProduct.inl y.left) * (e0 * ((zeta0 p act ^ n : (QXG p act)ˣ) :
            QXG p act)) * ofX (inP p act y.right) := by rw [hmid, hζε]
      _ = e0 := by rw [← hmid, h1, mul_one]
  have hZ := mem_of_epsIdem_mul _ hε
  obtain ⟨z, hz, hzeq⟩ := hZ
  have hz' : (⟨1, z⟩ : XG p act) = ⟨y.left, v p ^ n * y.right⟩ := by
    rw [SemidirectProduct.mk_eq_inl_mul_inr, SemidirectProduct.mk_eq_inl_mul_inr, map_one,
      one_mul]
    exact hzeq
  have hq : y.left = 1 := (congrArg SemidirectProduct.left hz').symm
  have hvx : v p ^ n * y.right ∈ Zi p (some 0) := by
    have h5 : z = v p ^ n * y.right := congrArg SemidirectProduct.right hz'
    rw [← h5]; exact hz
  have hn : n = 0 := by
    have h1 : phiP p (v p ^ n * y.right) = 1 := Zi_le_ker p _ hvx
    rw [map_mul, map_pow, phiP_v, one_pow, one_mul] at h1
    simp [n, h1]
  have hx : y.right = 1 := by
    have h := congrArg (fun u : (QXG p act)ˣ => (u : QXG p act)) hy
    simp only [hval, hq, hn, pow_zero, Units.val_one, mul_one, map_one, one_mul] at h
    have := MonoidAlgebra.of_injective (h.trans (map_one _).symm)
    simpa [inP] using congrArg SemidirectProduct.right this
  exact SemidirectProduct.ext hq hx

/-! ### `⟨Q, S, d⟩` -/

/-- `d = κ s`, as a unit (`f₂ (v⁻¹ s)`). -/
def dUnit : (QXG p act)ˣ := f₂ p act ((v p)⁻¹ * s p)

theorem phiP_vs : phiP p ((v p)⁻¹ * s p) = Multiplicative.ofAdd 1 := by
  rw [map_mul, map_inv, phiP_v, phiP_s, inv_one, one_mul]

theorem dUnit_eq : dUnit p act = kappaU p act * ofU p act (inP p act (s p)) := by
  have hφ : (Multiplicative.toAdd (phiP p ((v p)⁻¹ * s p))).val = 1 := by
    rw [phiP_vs, toAdd_ofAdd]; exact val_one_of_one_lt hp.out.one_lt
  have hunit : dUnit p act = kappaU p act * ofU p act (inP p act (s p)) := by
    have h0 : dUnit p act = zeta0 p act * ofU p act (inP p act ((v p)⁻¹ * s p)) := by
      show zeta0 p act ^ (Multiplicative.toAdd (phiP p ((v p)⁻¹ * s p))).val *
        ofU p act (inP p act ((v p)⁻¹ * s p)) = _
      rw [hφ, pow_one]
    rw [h0, zeta0, map_mul (inP p act), map_mul (ofU p act), map_inv, map_inv]
    have hc' : kappaU p act * (ofU p act (inP p act (v p)))⁻¹ =
        (ofU p act (inP p act (v p)))⁻¹ * kappaU p act :=
      (show Commute (kappaU p act) (ofU p act (inP p act (v p))) from kappaU_comm_v p act).inv_right.eq
    rw [mul_assoc, ← mul_assoc (kappaU p act), hc']
    group
  exact hunit

theorem dUnit_val : (dUnit p act : QXG p act) = kappa p act * ofX (inP p act (s p)) := by
  rw [dUnit_eq]; rfl

/-- `d⁻¹ = s⁻¹ κ^(p-1)`. -/
theorem dUnit_inv_val : (((dUnit p act)⁻¹ : (QXG p act)ˣ) : QXG p act) =
    ofX (inP p act (s p)⁻¹) * kappa p act ^ (p - 1) := by
  rw [dUnit_eq, mul_inv_rev, Units.val_mul, ← map_inv (ofU p act), ← map_inv (inP p act)]; rfl

/-- The paper's `Y = ⟨Q, S, d⟩`, inside `(ℚX)ˣ`. -/
def Yunits : Subgroup (QXG p act)ˣ :=
  Subgroup.closure
    ((Set.range fun q : Qg => ofU p act (SemidirectProduct.inl q)) ∪
     (Set.range fun x : S p => ofU p act (inP p act x)) ∪ {dUnit p act})

theorem yHom_range : (yHom p act).range = Yunits p act := by
  have hf₂S : ∀ x ∈ S p, f₂ p act x = ofU p act (inP p act x) := fun x hx => by
    have : phiP p x = 1 := hx
    simp [f₂, this]
  have hyl : ∀ q : Qg, yHom p act (SemidirectProduct.inl q) = f₁ p act q := fun q =>
    SemidirectProduct.lift_inl _ _ _ q
  have hyr : ∀ x : P p, yHom p act (SemidirectProduct.inr x) = f₂ p act x := fun x =>
    SemidirectProduct.lift_inr _ _ _ x
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    have hdecomp : ∃ x₀ ∈ S p, ∃ k : ℕ, y.right = x₀ * ((v p)⁻¹ * s p) ^ k := by
      refine ⟨y.right * (((v p)⁻¹ * s p) ^ (Multiplicative.toAdd (phiP p y.right)).val)⁻¹, ?_,
        (Multiplicative.toAdd (phiP p y.right)).val, by group⟩
      change phiP p _ = 1
      rw [map_mul, map_inv, map_pow, phiP_vs, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd, mul_inv_cancel]
    obtain ⟨x₀, hx₀, k, hk⟩ := hdecomp
    rw [← SemidirectProduct.inl_left_mul_inr_right y, map_mul, hyl, hyr, hk, map_mul, map_pow,
      hf₂S x₀ hx₀]
    refine mul_mem ?_ (mul_mem ?_ (pow_mem ?_ k))
    · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨y.left, rfl⟩))
    · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨⟨x₀, hx₀⟩, rfl⟩))
    · exact Subgroup.subset_closure (Or.inr (Set.mem_singleton_iff.mpr rfl))
  · rw [Yunits, Subgroup.closure_le]
    rintro u ((⟨q, rfl⟩ | ⟨⟨x, hx⟩, rfl⟩) | hu)
    · exact ⟨_, hyl q⟩
    · exact ⟨SemidirectProduct.inr x, (hyr x).trans (hf₂S x hx)⟩
    · rw [Set.mem_singleton_iff] at hu
      exact ⟨SemidirectProduct.inr ((v p)⁻¹ * s p), (hyr _).trans hu.symm⟩

/-- Lemma 4.7(d) (with (b) implicit): `⟨Q, S, d⟩ ≅ Y`. -/
theorem Yunits_equiv : Nonempty (Yunits p act ≃* YG p act) :=
  ⟨((MonoidHom.ofInjective (yHom_injective p act)).trans
    (MulEquiv.subgroupCongr (yHom_range p act))).symm⟩

theorem card_Yunits : Nat.card (Yunits p act) = Nat.card (XG p act) := by
  rw [Nat.card_congr (Yunits_equiv p act).some.toEquiv, card_YG, card_XG]

end XY

end OddIso

end
