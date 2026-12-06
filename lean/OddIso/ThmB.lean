module

public import OddIso.Kappa
public import OddIso.Q2
public import OddIso.DData
public import OddIso.Hyper
public import OddIso.Twist.Twist

@[expose] public section

/-!
# Theorem B for `j = 1` (paper, §4)

For `X = Q ⋊ P` (`XG p act`), the data of Theorem 2.1 (`Twist.TwistData`) for
`φ_X : X → 𝔽_p`, `φ_X(q x) = φ(x)` (`phiX`), and `s ∈ P ≤ X` (`sX`), built from
`Q2Data` (the idempotents `E_k` of `ℚQ`) and `DData` (the idempotents `D_i` of `ℚX`):

* `κ = kappa` (Lemma 4.3 / `lem_Y_a`); `p² κ ∈ ℤ[ker φ_X]` (`psq_kappa_mem`);
* `θ = β κ` with `β = ε_Q v + Σ_k z₀^k E_k` (`beta`, `theta`); `θ` is central
  (`theta_central`, Lemma 4.5), `θ^p = 1` (`theta_pow`), `θ κ^(p-1) = β` and
  `κ θ^(p-1) = β^(p-1)` are `p`-integral (`beta_integral`);
* the `D_i` of `DData`, with `θ (1 - Σ D_i) = 1 - Σ D_i` (`theta_D`, end of Lemma 4.6).

Then `Twist.TwistData.twist` gives `ℤX ≅ ℤ[⟨ker φ_X, κ s⟩]`, and `⟨ker φ_X, κ s⟩ = Yunits ≅ Y`
(`Y_eq_Yunits`, `Yunits_equiv`). This is `thmB`.

Convention: Lean's `P` is the opposite of the paper's group. With `ψ = psiP`, conjugation
`y ↦ x⁻¹ y x` (`cj x`) by `x ∈ P` maps `v ↦ v z₀^{-ψ(x)}`, `κ ↦ z₀^{ψ(x)} κ` and
`E_k ↦ E_{k + ψ(x)}`. Hence `β` uses `z₀^k E_k` where the paper has `z₀^{-k} E_k`.
-/

noncomputable section

namespace OddIso

namespace XY

/-- An element of `ℚG` that commutes with every `g ∈ G` is central. -/
theorem commute_of_forall_of {G : Type} [Group G] {a : MonoidAlgebra ℚ G}
    (h : ∀ g, a * MonoidAlgebra.of ℚ G g = MonoidAlgebra.of ℚ G g * a) (b : MonoidAlgebra ℚ G) :
    a * b = b * a := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, zero_mul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single g r => rw [← MonoidAlgebra.smul_of, mul_smul_comm, smul_mul_assoc, h]

/-- If `t` is central and `t F = c F`, then `t^n F = c^n F`. -/
theorem pow_mul_of_mul {A : Type*} [Monoid A] {t c F : A} (ht : ∀ y, t * y = y * t)
    (h : t * F = c * F) (n : ℕ) : t ^ n * F = c ^ n * F := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, ht, mul_assoc, h, ← mul_assoc, ← pow_succ]

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {Qg : Type} [Group Qg] [Finite Qg]
  (act : Pbar p →* MulAut Qg)

local notation "ofX" => MonoidAlgebra.of ℚ (XG p act)

/-! ### `φ_X`, `s_X` and `ker φ_X = Q S` -/

/-- `φ_X : X → 𝔽_p`, `φ_X(q x) = φ(x)`. -/
def phiX : XG p act →* Multiplicative (ZMod p) := (phiP p).comp SemidirectProduct.rightHom

/-- `s ∈ X`. -/
def sX : XG p act := inP p act (s p)

omit [Finite Qg] in
theorem mem_ker_phiX {g : XG p act} : g ∈ (phiX p act).ker ↔ g.right ∈ S p := Iff.rfl

omit [Finite Qg] in
theorem inl_mem_ker (q : Qg) : (SemidirectProduct.inl q : XG p act) ∈ (phiX p act).ker :=
  (mem_ker_phiX p act).2 (one_mem (S p))

omit [Finite Qg] in
theorem inP_mem_ker {x : P p} (hx : x ∈ S p) : inP p act x ∈ (phiX p act).ker :=
  (mem_ker_phiX p act).2 hx

theorem zElt_mem_S (c : ZMod p × ZMod p) : zElt p c ∈ S p :=
  N_le_ker_phiP p (Z_le_N p ((mem_Z_iff p _).2 ⟨c, rfl⟩))

theorem ni_mem_S (i : Option (ZMod p)) : ni p i ∈ S p := N_le_ker_phiP p (ni_props p i).1

omit [Finite Qg] in
theorem of_mem_ZX0 {g : XG p act} (hg : g ∈ (phiX p act).ker) :
    ofX g ∈ Twist.ZX0 (phiX p act) :=
  (Twist.mem_ZX0 _).2 (Submodule.subset_span ⟨g, hg, rfl⟩)

omit [Finite Qg] in
theorem of_inP_mem {x : P p} (hx : x ∈ S p) : ofX (inP p act x) ∈ Twist.ZX0 (phiX p act) :=
  of_mem_ZX0 p act (inP_mem_ker p act hx)

/-! ### `ℚQ ⊆ ℚX` -/

/-- `ℚQ → ℚX`, induced by `Q ≤ X`. -/
def inlQ : MonoidAlgebra ℚ Qg →ₐ[ℚ] QXG p act :=
  MonoidAlgebra.mapDomainAlgHom ℚ ℚ (SemidirectProduct.inl : Qg →* XG p act)

omit [Finite Qg] in
theorem inlQ_single (q : Qg) (r : ℚ) :
    inlQ p act (MonoidAlgebra.single q r) = MonoidAlgebra.single (SemidirectProduct.inl q) r := by
  simp [inlQ]

omit [Finite Qg] in
theorem inlQ_of (q : Qg) :
    inlQ p act (MonoidAlgebra.of ℚ Qg q) = ofX (SemidirectProduct.inl q) := by
  simp [inlQ]

omit [Finite Qg] in
theorem inl_mem_N₁ (q : Qg) : (SemidirectProduct.inl q : XG p act) ∈ N₁ p act := ⟨q, rfl⟩

theorem epsQX_mul_inl (q : Qg) : epsQX p act * ofX (SemidirectProduct.inl q) = epsQX p act :=
  epsIdem_mul_of_mem _ (inl_mem_N₁ p act q)

theorem inl_mul_epsQX (q : Qg) : ofX (SemidirectProduct.inl q) * epsQX p act = epsQX p act :=
  of_mul_epsIdem_of_mem _ (inl_mem_N₁ p act q)

theorem epsQX_central (b : QXG p act) : epsQX p act * b = b * epsQX p act :=
  epsIdem_central _ b

theorem epsQX_commute (b : QXG p act) : Commute (epsQX p act) b := epsQX_central p act b

theorem epsQX_idem : epsQX p act * epsQX p act = epsQX p act := epsIdem_idem _

/-- `ε_Q ∈ ℚQ` goes to `ε_Q ∈ ℚX`. -/
theorem epsQX_eq : inlQ p act (epsIdem (⊤ : Subgroup Qg)) = epsQX p act := by
  rw [inlQ, MonoidAlgebra.mapDomainAlgHom_apply,
    mapDomain_epsIdem _ SemidirectProduct.inl_injective, ← MonoidHom.range_eq_map]
  rfl

omit [Finite Qg] in
/-- `x⁻¹ q x = act(x̄⁻¹) q` in `X`. -/
theorem conj_inl (x : P p) (q : Qg) :
    inP p act x⁻¹ * SemidirectProduct.inl q * inP p act x =
      SemidirectProduct.inl (act ((x⁻¹ : P p) : Pbar p) q) := by
  have h := SemidirectProduct.inl_aut (φ := act.comp (QuotientGroup.mk' (N p))) x⁻¹ q
  rw [inv_inv] at h
  exact h.symm

omit [Finite Qg] in
/-- `x q = act(x̄) q · x` in `X`. -/
theorem inP_mul_inl (x : P p) (q : Qg) :
    inP p act x * SemidirectProduct.inl q =
      SemidirectProduct.inl (act (x : Pbar p) q) * inP p act x := by
  have h : (SemidirectProduct.inl (act (x : Pbar p) q) : XG p act) =
      inP p act x * SemidirectProduct.inl q * inP p act x⁻¹ :=
    SemidirectProduct.inl_aut (φ := act.comp (QuotientGroup.mk' (N p))) x q
  rw [h, mul_assoc _ (inP p act x⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]

omit [Finite Qg] in
/-- Conjugation by `x ∈ P` on `ℚQ ⊆ ℚX`. -/
theorem conj_inlQ (x : P p) (a : MonoidAlgebra ℚ Qg) :
    ofX (inP p act x⁻¹) * inlQ p act a * ofX (inP p act x) =
      inlQ p act (MonoidAlgebra.mapDomain (act ((x⁻¹ : P p) : Pbar p)) a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb, MonoidAlgebra.mapDomain_add, map_add]
  | single q r =>
    simp only [MonoidAlgebra.mapDomain_single, inlQ_single, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul, mul_one, conj_inl]

omit [Finite Qg] in
/-- Anything commuting with `Q` commutes with `ℚQ`. -/
theorem comm_inlQ {y : QXG p act}
    (h : ∀ q : Qg, y * ofX (SemidirectProduct.inl q) = ofX (SemidirectProduct.inl q) * y)
    (a : MonoidAlgebra ℚ Qg) : y * inlQ p act a = inlQ p act a * y := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, mul_zero, zero_mul]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | single q r => rw [← MonoidAlgebra.smul_of, map_smul, inlQ_of, mul_smul_comm, smul_mul_assoc, h]

/-! ### `z₀^k` -/

/-- `z₀^k ∈ ℚX` for `k ∈ 𝔽_p`. -/
def zp (k : ZMod p) : QXG p act := ofX (inP p act (zElt p (k, 0)))

omit [Finite Qg] in
theorem zp_add (j k : ZMod p) : zp p act (j + k) = zp p act j * zp p act k := by
  rw [zp, zp, zp, ← map_mul, ← map_mul, ← zElt_add, Prod.mk_add_mk, add_zero]

omit [Finite Qg] in
theorem zp_zero : zp p act 0 = 1 := by
  rw [zp, show ((0 : ZMod p), (0 : ZMod p)) = 0 from rfl, zElt_zero, map_one, map_one]

theorem zElt_mem_Z0 (k : ZMod p) : zElt p (k, 0) ∈ Zi p (some 0) :=
  (mem_Zi_iff p (some 0) (k, 0)).2 ⟨k, by simp [coZ]⟩

omit [Finite Qg] in
theorem zp_central (k : ZMod p) (b : QXG p act) : zp p act k * b = b * zp p act k := by
  have hz : zElt p (k, 0) ∈ Z p := (mem_Z_iff p _).2 ⟨_, rfl⟩
  refine commute_of_forall_of (fun g => ?_) b
  rw [zp, ← map_mul, ← map_mul, inP_central p act (Z_le_N p hz) (Z_le_center p hz)]

omit [Finite Qg] in
theorem zp_commute (k : ZMod p) (b : QXG p act) : Commute (zp p act k) b := zp_central p act k b

theorem eps0_mul_zp (k : ZMod p) :
    epsZi p act (some 0) * zp p act k = epsZi p act (some 0) :=
  epsZi_absorb p act (some 0) (zElt_mem_Z0 p k)

omit [Finite Qg] in
theorem zp_natCast (n : ℕ) : ofX (inP p act (z₀ p ^ n)) = zp p act (n : ZMod p) := by
  have h : n • ((1 : ZMod p), (0 : ZMod p)) = ((n : ZMod p), 0) := by ext <;> simp
  rw [zp, z₀_eq, ← zElt_nsmul, h]

omit [Finite Qg] in
theorem zp_pow (k : ZMod p) : zp p act k ^ p = 1 := by
  have h : p • (k, (0 : ZMod p)) = 0 := by ext <;> simp
  rw [zp, ← map_pow, ← map_pow, ← zElt_nsmul, h, zElt_zero, map_one, map_one]

omit [Finite Qg] in
theorem zp_mem (k : ZMod p) : zp p act k ∈ Twist.ZX0 (phiX p act) :=
  of_inP_mem p act (zElt_mem_S p _)

/-! ### Conjugation by `P` -/

/-- Conjugation `y ↦ x⁻¹ y x` by `x ∈ P`. -/
def cj (x : P p) : QXG p act →+* QXG p act := Twist.conjRingHom (ofU p act (inP p act x))⁻¹

omit [Finite Qg] in
theorem cj_apply (x : P p) (y : QXG p act) :
    cj p act x y = ofX (inP p act x⁻¹) * y * ofX (inP p act x) := by
  rw [cj, Twist.conjRingHom_apply, inv_inv, ← map_inv (ofU p act), ← map_inv (inP p act),
    ofU_val, ofU_val]

omit [Finite Qg] in
theorem of_inP_mul_inv (x : P p) : ofX (inP p act x) * ofX (inP p act x⁻¹) = 1 := by
  rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

omit [Finite Qg] in
theorem of_inP_inv_mul (x : P p) : ofX (inP p act x⁻¹) * ofX (inP p act x) = 1 := by
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

omit [Finite Qg] in
theorem comm_of_cj {x : P p} {y : QXG p act} (h : cj p act x y = y) :
    Commute y (ofX (inP p act x)) := by
  rw [cj_apply] at h
  calc y * ofX (inP p act x)
      = ofX (inP p act x) * (ofX (inP p act x⁻¹) * y * ofX (inP p act x)) := by
        rw [← mul_assoc, ← mul_assoc, of_inP_mul_inv, one_mul]
    _ = ofX (inP p act x) * y := by rw [h]

omit [Finite Qg] in
theorem cj_eq_of_comm {x : P p} {y : QXG p act}
    (h : y * ofX (inP p act x) = ofX (inP p act x) * y) : cj p act x y = y := by
  rw [cj_apply, mul_assoc, h, ← mul_assoc, of_inP_inv_mul, one_mul]

/-- `x⁻¹ v x = v z₀^{ψ(x⁻¹)}` in `P`. -/
theorem conj_v_P (x : P p) :
    x⁻¹ * v p * x = v p * z₀ p ^ (Multiplicative.toAdd (x⁻¹).right).1.val := by
  have h := comm_v p x⁻¹
  rw [commutatorElement_def, inv_inv] at h
  have hc : z₀ p ^ (Multiplicative.toAdd (x⁻¹).right).1.val * v p =
      v p * z₀ p ^ (Multiplicative.toAdd (x⁻¹).right).1.val :=
    (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (z₀_mem_center p) _) (v p)).symm
  rw [← hc, ← h]
  group

theorem psiP_eq_val (x : P p) :
    Multiplicative.toAdd (psiP p x) = (((Multiplicative.toAdd x.right).1.val : ℕ) : ZMod p) := by
  rw [psiP_apply, ZMod.castHom_apply, ZMod.cast_eq_val]

omit [Finite Qg] in
theorem cj_V (x : P p) : cj p act x (ofX (inP p act (v p))) =
    ofX (inP p act (v p)) * zp p act (-Multiplicative.toAdd (psiP p x)) := by
  rw [cj_apply, ← map_mul, ← map_mul, ← map_mul, ← map_mul, conj_v_P, map_mul, map_mul,
    zp_natCast, ← psiP_eq_val, map_inv, toAdd_inv]

theorem cj_kappa (x : P p) :
    cj p act x (kappa p act) = zp p act (Multiplicative.toAdd (psiP p x)) * kappa p act := by
  have h1 : cj p act x (ofX (inP p act (v p)) * kappa p act) =
      ofX (inP p act (v p)) * kappa p act := by
    apply cj_eq_of_comm
    have h := congrArg Units.val (zeta0_comm p act x)
    rw [Units.val_mul, Units.val_mul, zeta0_val, ofU_val] at h
    exact h
  rw [map_mul, cj_V] at h1
  calc cj p act x (kappa p act)
      = zp p act (Multiplicative.toAdd (psiP p x)) * (ofX (inP p act (v p)⁻¹) *
          (ofX (inP p act (v p)) * zp p act (-Multiplicative.toAdd (psiP p x)) *
            cj p act x (kappa p act))) := by
        rw [← mul_assoc (ofX _), ← mul_assoc (ofX _), of_inP_inv_mul, one_mul, ← mul_assoc,
          ← zp_add, add_neg_cancel, zp_zero, one_mul]
    _ = zp p act (Multiplicative.toAdd (psiP p x)) * kappa p act := by
        rw [h1, ← mul_assoc (ofX _), of_inP_inv_mul, one_mul]

omit [Finite Qg] in
theorem cj_zp (x : P p) (k : ZMod p) : cj p act x (zp p act k) = zp p act k :=
  cj_eq_of_comm p act (zp_central p act k _)

theorem cj_epsQX (x : P p) : cj p act x (epsQX p act) = epsQX p act :=
  cj_eq_of_comm p act (epsQX_central p act _)

/-! ### The idempotents `E_k` in `ℚX`, `β` and `θ` -/

section E

variable (E : Q2Data p act)

/-- `E_k ∈ ℚX`. -/
def EX (k : ZMod p) : QXG p act := inlQ p act (E.E k)

theorem EX_mul (i j : ZMod p) :
    EX p act E i * EX p act E j = if i = j then EX p act E i else 0 := by
  rw [EX, EX, ← map_mul, E.mul_E, apply_ite (inlQ p act), map_zero]

theorem sum_EX : ∑ k, EX p act E k = 1 - epsQX p act := by
  simp only [EX, ← map_sum, E.sum_E, map_sub, map_one, epsQX_eq]

theorem epsQX_eq_sub : epsQX p act = 1 - ∑ k, EX p act E k := by
  rw [sum_EX, sub_sub_cancel]

theorem EX_mul_epsQX (k : ZMod p) : EX p act E k * epsQX p act = 0 := by
  rw [epsQX_eq_sub p act E, mul_sub, mul_one, Finset.mul_sum]
  simp only [EX_mul, Fintype.sum_ite_eq, sub_self]

theorem epsQX_mul_EX (k : ZMod p) : epsQX p act * EX p act E k = 0 := by
  rw [epsQX_central, EX_mul_epsQX]

theorem EX_comm_inl (k : ZMod p) (q : Qg) :
    EX p act E k * ofX (SemidirectProduct.inl q) = ofX (SemidirectProduct.inl q) * EX p act E k := by
  rw [EX, ← inlQ_of, ← map_mul, ← map_mul, E.central_E]

theorem EX_commute_inl (k : ZMod p) (q : Qg) :
    Commute (EX p act E k) (ofX (SemidirectProduct.inl q)) := EX_comm_inl p act E k q

theorem conj_EX (x : P p) (k : ZMod p) :
    ofX (inP p act x⁻¹) * EX p act E k * ofX (inP p act x) =
      EX p act E (k + Multiplicative.toAdd (psiP p x)) := by
  rw [EX, EX, conj_inlQ, E.act_E, psiBar_mk, map_inv, toAdd_inv, sub_neg_eq_add]

theorem cj_EX (x : P p) (k : ZMod p) :
    cj p act x (EX p act E k) = EX p act E (k + Multiplicative.toAdd (psiP p x)) := by
  rw [cj_apply, conj_EX]

theorem kappa_comm_EX (k : ZMod p) : kappa p act * EX p act E k = EX p act E k * kappa p act :=
  comm_inlQ p act (fun q => (lem_Y_a p act).2.2.1 q) (E.E k)

/-- `Σ_k z₀^k E_k`. -/
def Ez : QXG p act := ∑ k, zp p act k * EX p act E k

/-- `β = ε_Q v + Σ_k z₀^k E_k`. -/
def beta : QXG p act := epsQX p act * ofX (inP p act (v p)) + Ez p act E

/-- `θ = β κ`. -/
def theta : QXG p act := beta p act E * kappa p act

theorem cj_Ez (x : P p) :
    cj p act x (Ez p act E) = zp p act (-Multiplicative.toAdd (psiP p x)) * Ez p act E := by
  rw [Ez, map_sum, Finset.mul_sum]
  simp only [map_mul, cj_zp, cj_EX]
  generalize Multiplicative.toAdd (psiP p x) = c
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun k => by
    show zp p act k * EX p act E (k + c) = zp p act (-c) * (zp p act (k + c) * EX p act E (k + c))
    rw [← mul_assoc, ← zp_add, show -c + (k + c) = k by ring])

theorem cj_beta (x : P p) :
    cj p act x (beta p act E) = zp p act (-Multiplicative.toAdd (psiP p x)) * beta p act E := by
  rw [beta, map_add, map_mul, cj_epsQX, cj_V, cj_Ez, mul_add, ← mul_assoc,
    zp_central p act _ (epsQX p act * ofX (inP p act (v p)))]

theorem cj_theta (x : P p) : cj p act x (theta p act E) = theta p act E := by
  rw [theta, map_mul, cj_beta, cj_kappa, mul_assoc, ← mul_assoc (beta p act E),
    ← zp_central p act _ (beta p act E), ← mul_assoc, ← mul_assoc, ← zp_add, neg_add_cancel,
    zp_zero, one_mul]

/-! #### `θ` is central (Lemma 4.5) -/

theorem epsQX_V_commute_inl (q : Qg) :
    Commute (epsQX p act * ofX (inP p act (v p))) (ofX (SemidirectProduct.inl q)) := by
  have h1 : epsQX p act * ofX (inP p act (v p)) * ofX (SemidirectProduct.inl q) =
      epsQX p act * ofX (inP p act (v p)) := by
    rw [mul_assoc, ← map_mul, inP_mul_inl, map_mul, ← mul_assoc, epsQX_mul_inl]
  have h2 : ofX (SemidirectProduct.inl q) * (epsQX p act * ofX (inP p act (v p))) =
      epsQX p act * ofX (inP p act (v p)) := by
    rw [← mul_assoc, inl_mul_epsQX]
  exact h1.trans h2.symm

theorem kappa_commute_inl (q : Qg) : Commute (kappa p act) (ofX (SemidirectProduct.inl q)) :=
  (lem_Y_a p act).2.2.1 q

theorem beta_commute_inl (q : Qg) : Commute (beta p act E) (ofX (SemidirectProduct.inl q)) :=
  (epsQX_V_commute_inl p act q).add_left
    (Commute.sum_left _ _ _ fun k _ => (zp_commute p act k _).mul_left (EX_commute_inl p act E k q))

theorem theta_commute_inl (q : Qg) : Commute (theta p act E) (ofX (SemidirectProduct.inl q)) :=
  (beta_commute_inl p act E q).mul_left (kappa_commute_inl p act q)

theorem theta_commute_inP (x : P p) : Commute (theta p act E) (ofX (inP p act x)) :=
  comm_of_cj p act (cj_theta p act E x)

theorem theta_comm_of (g : XG p act) : theta p act E * ofX g = ofX g * theta p act E := by
  have hg : SemidirectProduct.inl g.left * inP p act g.right = g :=
    SemidirectProduct.inl_left_mul_inr_right g
  rw [← hg, map_mul, ← mul_assoc, (theta_commute_inl p act E g.left).eq, mul_assoc,
    (theta_commute_inP p act E g.right).eq, ← mul_assoc]

/-- Lemma 4.5: `θ` is central in `ℚX`. -/
theorem theta_central (b : QXG p act) : theta p act E * b = b * theta p act E :=
  commute_of_forall_of (theta_comm_of p act E) b

/-! #### `θ^p = 1` -/

theorem Ez_mul_epsQX : Ez p act E * epsQX p act = 0 := by
  rw [Ez, Finset.sum_mul]
  exact Finset.sum_eq_zero fun k _ => by rw [mul_assoc, EX_mul_epsQX, mul_zero]

theorem beta_mul_epsQX :
    beta p act E * epsQX p act = ofX (inP p act (v p)) * epsQX p act := by
  rw [beta, add_mul, Ez_mul_epsQX, add_zero, epsQX_central p act (ofX (inP p act (v p))),
    mul_assoc, epsQX_idem]

theorem theta_mul_epsQX :
    theta p act E * epsQX p act = ofX (inP p act (v p)) * kappa p act * epsQX p act := by
  rw [theta, mul_assoc, ← epsQX_central p act (kappa p act), ← mul_assoc, beta_mul_epsQX,
    mul_assoc, epsQX_central p act (kappa p act), ← mul_assoc]

theorem Ez_mul_EX (k : ZMod p) : Ez p act E * EX p act E k = zp p act k * EX p act E k := by
  rw [Ez, Finset.sum_mul]
  simp only [mul_assoc, EX_mul, mul_ite, mul_zero, Fintype.sum_ite_eq']

theorem beta_mul_EX (k : ZMod p) : beta p act E * EX p act E k = zp p act k * EX p act E k := by
  rw [beta, add_mul, Ez_mul_EX, epsQX_central p act (ofX (inP p act (v p))), mul_assoc,
    epsQX_mul_EX, mul_zero, zero_add]

theorem theta_mul_EX (k : ZMod p) :
    theta p act E * EX p act E k = zp p act k * kappa p act * EX p act E k := by
  rw [theta, mul_assoc, kappa_comm_EX, ← mul_assoc, beta_mul_EX, mul_assoc, ← kappa_comm_EX,
    ← mul_assoc]

theorem theta_pow : theta p act E ^ p = 1 := by
  have hc := theta_central p act E
  have hV : (ofX (inP p act (v p)) * kappa p act) ^ p = 1 := by
    have h := congrArg Units.val (zeta0_pow_p p act)
    rwa [Units.val_pow_eq_pow_val, zeta0_val, Units.val_one] at h
  have hz : ∀ k, (zp p act k * kappa p act) ^ p = 1 := fun k => by
    rw [(zp_commute p act k (kappa p act)).mul_pow, zp_pow, (lem_Y_a p act).1, one_mul]
  have he : theta p act E ^ p * epsQX p act = epsQX p act := by
    rw [pow_mul_of_mul hc (theta_mul_epsQX p act E), hV, one_mul]
  have hE : ∀ k, theta p act E ^ p * EX p act E k = EX p act E k := fun k => by
    rw [pow_mul_of_mul hc (theta_mul_EX p act E k), hz, one_mul]
  have h1 : epsQX p act + ∑ k, EX p act E k = 1 := by rw [sum_EX]; abel
  calc theta p act E ^ p = theta p act E ^ p * (epsQX p act + ∑ k, EX p act E k) := by
        rw [h1, mul_one]
    _ = epsQX p act + ∑ k, EX p act E k := by
        rw [mul_add, Finset.mul_sum, he]
        simp only [hE]
    _ = 1 := h1

/-! #### Integrality -/

theorem theta_mul_kpow : theta p act E * kappa p act ^ (p - 1) = beta p act E := by
  rw [theta, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.one_le, (lem_Y_a p act).1,
    mul_one]

theorem beta_commute_kappa : Commute (beta p act E) (kappa p act) := by
  have hVκ : Commute (ofX (inP p act (v p))) (kappa p act) := by
    have h := congrArg Units.val (kappaU_comm_v p act)
    rw [Units.val_mul, Units.val_mul] at h
    exact h.symm
  exact ((epsQX_commute p act _).mul_left hVκ).add_left
    (Commute.sum_left _ _ _ fun k _ =>
      (zp_commute p act k _).mul_left (kappa_comm_EX p act E k).symm)

theorem kappa_mul_theta_pow :
    kappa p act * theta p act E ^ (p - 1) = beta p act E ^ (p - 1) := by
  have hc := beta_commute_kappa p act E
  rw [theta, hc.mul_pow, ← mul_assoc, ← (hc.pow_left (p - 1)).eq, mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hp.out.one_le, (lem_Y_a p act).1, mul_one]


omit [Finite Qg] in
theorem inlQ_mem {a : MonoidAlgebra ℚ Qg}
    (ha : a ∈ Submodule.span ℤ (Set.range (MonoidAlgebra.of ℚ Qg))) :
    inlQ p act a ∈ Twist.ZX0 (phiX p act) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    rw [inlQ_of]
    exact of_mem_ZX0 p act (inl_mem_ker p act q)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul n x _ hx => rw [map_zsmul]; exact zsmul_mem hx n

theorem exists_int : ∃ c : ℕ, ¬ p ∣ c ∧
    ∀ k, c • E.E k ∈ Submodule.span ℤ (Set.range (MonoidAlgebra.of ℚ Qg)) := by
  choose cE hcE hEk using E.integral_E
  refine ⟨∏ k, cE k, Prime.not_dvd_finsetProd (Nat.prime_iff.mp hp.out) fun k _ => hcE k,
    fun k => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ cE (Finset.mem_univ k), mul_comm (cE k), mul_smul]
  exact nsmul_mem (hEk k) _

theorem epsIdem_top_eq : epsIdem (⊤ : Subgroup Qg) = 1 - ∑ k, E.E k := by
  rw [E.sum_E, sub_sub_cancel]

/-- `β = θ κ^(p-1)` is `p`-integral: `c β ∈ ℤ[ker φ_X]` for some `c` prime to `p`. -/
theorem beta_integral : ∃ c : ℕ, ¬ p ∣ c ∧ c • beta p act E ∈ Twist.ZX0 (phiX p act) := by
  obtain ⟨c, hc, hE⟩ := exists_int p act E
  have hone : (1 : MonoidAlgebra ℚ Qg) ∈ Submodule.span ℤ (Set.range (MonoidAlgebra.of ℚ Qg)) :=
    Submodule.subset_span ⟨1, map_one _⟩
  have heps : c • epsQX p act ∈ Twist.ZX0 (phiX p act) := by
    rw [← epsQX_eq, ← map_nsmul, epsIdem_top_eq p act E, smul_sub, Finset.smul_sum]
    exact inlQ_mem p act (sub_mem (nsmul_mem hone c) (sum_mem fun k _ => hE k))
  have hEX : ∀ k, c • EX p act E k ∈ Twist.ZX0 (phiX p act) := fun k => by
    rw [EX, ← map_nsmul]
    exact inlQ_mem p act (hE k)
  refine ⟨c, hc, ?_⟩
  rw [beta, Ez, smul_add, Finset.smul_sum, ← smul_mul_assoc]
  refine add_mem (mul_mem heps (of_inP_mem p act (show v p ∈ S p from phiP_v p)))
    (sum_mem fun k _ => ?_)
  rw [← mul_smul_comm]
  exact mul_mem (zp_mem p act k) (hEX k)

/-! #### `θ (1 - Σ D_i) = 1 - Σ D_i` -/

theorem eps0_e_central (b : QXG p act) :
    epsZi p act (some 0) * epsQX p act * b = b * (epsZi p act (some 0) * epsQX p act) := by
  rw [mul_assoc, epsQX_central p act b, ← mul_assoc, epsZi_central p act (some 0) b, mul_assoc]

theorem theta_mul_eps0_EX (k : ZMod p) :
    theta p act E * (epsZi p act (some 0) * EX p act E k) =
      epsZi p act (some 0) * EX p act E k := by
  rw [← mul_assoc, theta_central p act E (epsZi p act (some 0)), mul_assoc, theta_mul_EX,
    ← mul_assoc, ← mul_assoc, eps0_mul_zp, eps0_mul_kappa]

theorem theta_mul_eps0_e_epsV :
    theta p act E * (epsZi p act (some 0) * epsQX p act * epsV p act) =
      epsZi p act (some 0) * epsQX p act * epsV p act := by
  have hVε : ofX (inP p act (v p)) * epsV p act = epsV p act :=
    of_mul_epsIdem_of_mem _ (Subgroup.mem_zpowers _)
  calc theta p act E * (epsZi p act (some 0) * epsQX p act * epsV p act)
      = epsZi p act (some 0) * (theta p act E * epsQX p act) * epsV p act := by
        rw [← mul_assoc, ← mul_assoc, theta_central p act E (epsZi p act (some 0)),
          mul_assoc _ (theta p act E)]
    _ = epsZi p act (some 0) * (ofX (inP p act (v p)) * kappa p act * epsQX p act) *
          epsV p act := by rw [theta_mul_epsQX]
    _ = epsZi p act (some 0) * epsQX p act * (ofX (inP p act (v p)) * epsV p act) := by
        rw [← mul_assoc (epsZi p act (some 0)), ← mul_assoc (epsZi p act (some 0)),
          epsZi_central p act (some 0) (ofX (inP p act (v p))),
          mul_assoc (ofX (inP p act (v p))) _ (kappa p act), eps0_mul_kappa,
          mul_assoc (ofX (inP p act (v p))) (epsZi p act (some 0)) (epsQX p act),
          ← eps0_e_central p act]
        simp only [mul_assoc]
    _ = epsZi p act (some 0) * epsQX p act * epsV p act := by rw [hVε]

/-- End of the proof of Lemma 4.6: `θ D' = D'` for `D' = 1 - Σ D_i`. -/
theorem theta_D (D : DData p act) :
    theta p act E * (1 - ∑ i, D.D i) = 1 - ∑ i, D.D i := by
  rw [D.sum_D, mul_add, theta_mul_eps0_e_epsV, ← sum_EX p act E, Finset.mul_sum, Finset.mul_sum]
  simp only [theta_mul_eps0_EX]

end E

/-! ### `κ` -/

theorem psq_epsZi_mem (i : Option (ZMod p)) :
    (p ^ 2) • epsZi p act i ∈ Twist.ZX0 (phiX p act) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [epsZi_eq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, sq (p : ℚ), mul_assoc,
    mul_inv_cancel₀ hp0, mul_one, Nat.cast_smul_eq_nsmul ℚ]
  exact nsmul_mem (sum_mem fun n _ => of_inP_mem p act (zElt_mem_S p _)) _

theorem psq_epsZ_mem : (p ^ 2) • epsZ p act ∈ Twist.ZX0 (phiX p act) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [epsZ_eq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 hp0), one_smul]
  exact sum_mem fun c _ => of_inP_mem p act (zElt_mem_S p c)

/-- `p² κ ∈ ℤ[ker φ_X]`. -/
theorem psq_kappa_mem : (p ^ 2) • kappa p act ∈ Twist.ZX0 (phiX p act) := by
  rw [kappa, smul_add, Finset.smul_sum]
  refine add_mem (psq_epsZi_mem p act _) (sum_mem fun i _ => ?_)
  rw [← smul_mul_assoc, fi, smul_sub]
  exact mul_mem (sub_mem (psq_epsZi_mem p act i) (psq_epsZ_mem p act))
    (of_inP_mem p act (ni_mem_S p i))

/-- `κ⁻¹ x κ ∈ ker φ_X` for `x ∈ ker φ_X`. -/
theorem kappa_norm (x : XG p act) (hx : x ∈ (phiX p act).ker) :
    ∃ y ∈ (phiX p act).ker, ofX x * kappa p act = kappa p act * ofX y := by
  obtain ⟨hκp, -, hκQ, -, hκP⟩ := lem_Y_a p act
  have hb : phiP p x.right = 1 := (mem_ker_phiX p act).1 hx
  have hkk : kappa p act * kappa p act ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, hκp]
  refine ⟨SemidirectProduct.inl x.left * inP p act (v p * x.right * (v p)⁻¹), ?_, ?_⟩
  · rw [mem_ker_phiX, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul]
    show phiP p (v p * x.right * (v p)⁻¹) = 1
    simp only [map_mul, map_inv, phiP_v, hb, inv_one, mul_one]
  · have hg : SemidirectProduct.inl x.left * inP p act x.right = x :=
      SemidirectProduct.inl_left_mul_inr_right x
    calc ofX x * kappa p act
        = ofX (SemidirectProduct.inl x.left) * (kappa p act * kappa p act ^ (p - 1)) *
            ofX (inP p act x.right) * kappa p act := by
          rw [hkk, mul_one, ← map_mul, hg]
      _ = kappa p act * (ofX (SemidirectProduct.inl x.left) *
            (kappa p act ^ (p - 1) * ofX (inP p act x.right) * kappa p act)) := by
          rw [← mul_assoc (kappa p act) (ofX _), hκQ]
          simp only [mul_assoc]
      _ = kappa p act * ofX (SemidirectProduct.inl x.left * inP p act (v p * x.right * (v p)⁻¹)) := by
          rw [hκP, ← map_mul]

/-! ### `D` -/

theorem D_comm (D : DData p act) (i : ZMod p) (x : XG p act) (hx : x ∈ (phiX p act).ker) :
    D.D i * ofX x = ofX x * D.D i := by
  have hb : phiP p x.right = 1 := (mem_ker_phiX p act).1 hx
  have hP : Commute (D.D i) (ofX (inP p act x.right)) := by
    refine comm_of_cj p act ?_
    rw [cj_apply, map_inv, D.conj_D, hb, toAdd_one, add_zero]
  have hg : SemidirectProduct.inl x.left * inP p act x.right = x :=
    SemidirectProduct.inl_left_mul_inr_right x
  rw [← hg, map_mul, ← mul_assoc, D.comm_Q, mul_assoc, hP.eq, ← mul_assoc]

/-! ### Theorem B -/

/-- The data of Theorem 2.1 for `X = Q ⋊ P`, `φ_X` and `s`. -/
def twistData (E : Q2Data p act) (D : DData p act) :
    Twist.TwistData p (phiX p act) (sX p act) where
  κ := kappa p act
  θ := theta p act E
  D := D.D
  hs := phiP_s p
  κ_mem := Twist.mem_invP.2 ⟨2, (Twist.mem_ZX0 _).1 (psq_kappa_mem p act)⟩
  κ_pow := (lem_Y_a p act).1
  κ_comm := (lem_Y_a p act).2.2.2.1
  κ_norm := kappa_norm p act
  θ_comm := theta_comm_of p act E
  θ_pow := theta_pow p act E
  θκ_mem := by
    rw [theta_mul_kpow]
    obtain ⟨c, hc, h⟩ := beta_integral p act E
    exact Twist.mem_locP.2 ⟨c, hc, (Twist.mem_ZX0 _).1 h⟩
  κθ_mem := by
    rw [kappa_mul_theta_pow]
    have hβ : beta p act E ∈ Twist.locPSubring p (Twist.ZX0 (phiX p act)) := by
      obtain ⟨c, hc, h⟩ := beta_integral p act E
      exact Twist.mem_locPSubring.2 (Twist.mem_locP.2 ⟨c, hc, h⟩)
    exact Twist.mem_locPSubring.1 (pow_mem hβ (p - 1))
  D_mul := D.mul_D
  D_comm := fun i x hx => D_comm p act D i x hx
  D_shift := fun i => by
    have h := D.conj_D i (s p)
    rw [phiP_s, toAdd_ofAdd] at h
    exact h
  θ_D := theta_D p act E D

/-- `⟨ker φ_X, κ s⟩ = ⟨Q, S, d⟩` in `(ℚX)ˣ`. -/
theorem Y_eq_Yunits (E : Q2Data p act) (D : DData p act) :
    Twist.Y p (twistData p act E D) = Yunits p act := by
  have hks : (twistData p act E D).ks = dUnit p act :=
    Units.ext ((Twist.TwistData.val_ks _).trans (dUnit_val p act).symm)
  have hU : ∀ g : XG p act, (Twist.ofU g : (QXG p act)ˣ) = ofU p act g := fun g => Units.ext rfl
  apply le_antisymm
  · rw [Twist.Y, Subgroup.closure_le]
    rintro u (⟨g, hg, rfl⟩ | hu)
    · have h1 : ofU p act (SemidirectProduct.inl g.left) ∈ Yunits p act :=
        Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_union_left _ ⟨g.left, rfl⟩))
      have h2 : ofU p act (inP p act g.right) ∈ Yunits p act :=
        Subgroup.subset_closure (Set.mem_union_left _
          (Set.mem_union_right _ ⟨⟨g.right, (mem_ker_phiX p act).1 hg⟩, rfl⟩))
      have hg' : SemidirectProduct.inl g.left * inP p act g.right = g :=
        SemidirectProduct.inl_left_mul_inr_right g
      have h3 := mul_mem h1 h2
      rwa [← map_mul, hg', ← hU] at h3
    · rw [Set.mem_singleton_iff.1 hu, hks]
      exact Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))
  · rw [Yunits, Subgroup.closure_le]
    have hmem : ∀ g ∈ (phiX p act).ker, ofU p act g ∈ Twist.Y p (twistData p act E D) := by
      intro g hg
      rw [← hU]
      exact Subgroup.subset_closure (Set.mem_union_left _ ⟨g, hg, rfl⟩)
    rintro u ((⟨q, rfl⟩ | ⟨⟨x, hx⟩, rfl⟩) | hu)
    · exact hmem _ (inl_mem_ker p act q)
    · exact hmem _ (inP_mem_ker p act hx)
    · rw [Set.mem_singleton_iff.1 hu, ← hks]
      exact Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))

/-- **Theorem B** (`j = 1`): `ℤX ≅ ℤY` for `X = Q ⋊ P` and `Y = Q ⋊_σ P`, given the
idempotents `E_k` of (Q2′) and the idempotents `D_i` of Lemma 4.6. -/
theorem thmB (E : Q2Data p act) (D : DData p act) :
    Nonempty (MonoidAlgebra ℤ (XG p act) ≃+* MonoidAlgebra ℤ (YG p act)) := by
  obtain ⟨e₁⟩ := (twistData p act E D).twist (Fact.out : p ≠ 2)
  obtain ⟨e₃⟩ := Yunits_equiv p act
  exact ⟨e₁.trans (MonoidAlgebra.mapDomainRingEquiv ℤ
    ((MulEquiv.subgroupCongr (Y_eq_Yunits p act E D)).trans e₃))⟩

end XY

end OddIso

end
