module

public import OddIso.Adm.Model
public import OddIso.Adm.SemiLin
public import OddIso.HomH

@[expose] public section

/-!
# Lemma 6.7 (`lem:Abar`), Steps 1–3: from `α` to semilinear maps

Let `α ∈ Aut(Q)` with `α(g·x) = ρ(g)·α(x)` (Lemma 5.5, `abar_iff`, read on the model `PM`).

* Step 1 (`hU`, `hM`): `α` induces additive bijections `f_U` of `U = Q/M` and `f_M` of
  `M = Z(Q)` with `f_M(c(u,u')) = c(f_U u, f_U u')`, equivariant along `ρ`. This part is
  generic in `Heis c` (it only uses `Z(Heis c) = M` and the commutator formula).
* Steps 2 and 3 (`step3`, `fM_zeta_sq`), for `k = 𝔽_{q^f}`: `ρ(ā) = ā^{q^m}` for some
  `m < f`, and `f_U`, `f_M` are `Fr^m`-semilinear on `ζ` (hence on `k`, `SemiLin`). As `ρ(ā)`
  is central it acts on `U₁`, `U₂` as scalars `λ₁`, `λ₂`; from `c(ζu, u') = c(u, ζu')` and the
  surjectivity of `f_U` we get `c(Ax, y) = c(x, Ay)` (`A` = action of `ρ(ā)`), hence
  `λ₁ = λ₂`; `λ₁` is a root of the minimal polynomial of `ζ` over `𝔽_q`, hence a Frobenius
  conjugate `ζ^{q^m}`.
-/

noncomputable section

namespace OddIso

namespace Adm

/-! ### Step 1, generic -/

section HeisAut

variable {K U M : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]
  {c : U →ₗ[K] U →ₗ[K] M} [hc : Fact (∀ u, c u u = 0)]

theorem Heis.mem_center_iff (h2 : (2 : K) ≠ 0) (hrad : ∀ u, (∀ u', c u u' = 0) → u = 0)
    (x : Heis c) : x ∈ Subgroup.center (Heis c) ↔ x.u = 0 := by
  rw [← SetLike.mem_coe, Heis.center_eq h2 hrad]; rfl

theorem map_mem_center {G : Type} [Group G] (α : G ≃* G) {x : G}
    (hx : x ∈ Subgroup.center G) : α x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at hx ⊢
  intro g
  obtain ⟨g', rfl⟩ := α.surjective g
  rw [← map_mul, ← map_mul, hx g']

variable (α : Heis c ≃* Heis c)

theorem Heis.mk_eq_mul (u : U) (x : M) : (⟨u, x⟩ : Heis c) = ⟨u, 0⟩ * ⟨0, x⟩ := by
  refine Heis.ext (by simp) (by simp)

section
variable (h2 : (2 : K) ≠ 0) (hrad : ∀ u, (∀ u', c u u' = 0) → u = 0)
include h2 hrad

theorem alpha_center_u (x : M) : (α ⟨0, x⟩).u = 0 := by
  have h : (⟨0, x⟩ : Heis c) ∈ Subgroup.center (Heis c) := (Heis.mem_center_iff h2 hrad _).2 rfl
  exact (Heis.mem_center_iff h2 hrad _).1 (map_mem_center α h)

/-- Step 1: the map induced on `U = Q/M`. -/
def hU : U →+ U where
  toFun u := (α ⟨u, 0⟩).u
  map_zero' := alpha_center_u α h2 hrad 0
  map_add' u u' := by
    have e : (⟨u + u', 0⟩ : Heis c) =
        ⟨u, 0⟩ * ⟨u', 0⟩ * ⟨0, -((2 : K)⁻¹ • c u u')⟩ := by
      refine Heis.ext (by simp) ?_
      simp
    show (α _).u = (α _).u + (α _).u
    rw [e, map_mul, map_mul, Heis.mul_u, Heis.mul_u, alpha_center_u α h2 hrad, add_zero]

/-- Step 1: the map induced on `M = Z(Q)`. -/
def hM : M →+ M where
  toFun x := (α ⟨0, x⟩).x
  map_zero' := by
    show (α 1).x = 0
    rw [map_one]; rfl
  map_add' x x' := by
    have e : (⟨0, x + x'⟩ : Heis c) = ⟨0, x⟩ * ⟨0, x'⟩ := Heis.ext (by simp) (by simp)
    show (α _).x = (α _).x + (α _).x
    rw [e, map_mul, Heis.mul_x, alpha_center_u α h2 hrad, alpha_center_u α h2 hrad]
    simp

theorem hU_apply (u : U) : hU α h2 hrad u = (α ⟨u, 0⟩).u := rfl
theorem hM_apply (x : M) : hM α h2 hrad x = (α ⟨0, x⟩).x := rfl

theorem alpha_u (u : U) (x : M) : (α ⟨u, x⟩).u = hU α h2 hrad u := by
  rw [Heis.mk_eq_mul, map_mul, Heis.mul_u, alpha_center_u α h2 hrad, add_zero]; rfl

/-- Step 1: `f_M(c(u, u')) = c(f u, f u')`. -/
theorem hM_c (u u' : U) : hM α h2 hrad (c u u') = c (hU α h2 hrad u) (hU α h2 hrad u') := by
  have e := Heis.commutator_eq h2 (⟨u, 0⟩ : Heis c) ⟨u', 0⟩
  have e' := Heis.commutator_eq h2 (α ⟨u, 0⟩) (α ⟨u', 0⟩)
  rw [← map_mul, ← map_inv, ← map_mul, ← map_inv, ← map_mul, e] at e'
  exact congrArg Heis.x e'

theorem hU_injective : Function.Injective (hU α h2 hrad) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : α ⟨u, 0⟩ ∈ Subgroup.center (Heis c) := (Heis.mem_center_iff h2 hrad _).2 hu
  have h2' := map_mem_center α.symm h1
  rw [MulEquiv.symm_apply_apply] at h2'
  exact (Heis.mem_center_iff h2 hrad _).1 h2'

theorem hM_injective : Function.Injective (hM α h2 hrad) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have e : α ⟨0, x⟩ = 1 := Heis.ext (alpha_center_u α h2 hrad x) hx
  have := α.injective (e.trans (map_one α).symm)
  exact congrArg Heis.x this

end

end HeisAut

/-! ### Step 1 for `Q D` on the model -/

section StepQ

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {K : Type} [Field K] (D : QParams p K)
  (hφ : ∃ x, D.φ x ≠ 0) (ρ : PM p ≃* PM p) (α : Q D ≃* Q D)
  (hα : ∀ (g : PM p) (x : Q D), α (actM D g x) = actM D (ρ g) (α x))

/-- `f`, for `Q D`. -/
def fU : UQ p K →+ UQ p K := hU α D.h2 (cQ_radical D hφ)
/-- `f_M`, for `Q D`. -/
def fM : MQ p K →+ MQ p K := hM α D.h2 (cQ_radical D hφ)

include hα in
theorem fU_equivariant (g : PM p) (u : UQ p K) :
    fU D hφ α (rhoUM D g u) = rhoUM D (ρ g) (fU D hφ α u) := by
  have h := congrArg Heis.u (hα g ⟨u, 0⟩)
  rw [actM_apply, actM_apply] at h
  have h0 : rhoMM D g 0 = 0 := map_zero _
  rw [h0] at h
  exact h

include hα in
theorem fM_equivariant (g : PM p) (x : MQ p K) :
    fM D hφ α (rhoMM D g x) = rhoMM D (ρ g) (fM D hφ α x) := by
  have h := congrArg Heis.x (hα g ⟨0, x⟩)
  rw [actM_apply, actM_apply] at h
  have h0 : rhoUM D g 0 = 0 := map_zero _
  rw [h0] at h
  exact h

omit [Fact (p ≠ 2)] in
theorem fM_c (u u' : UQ p K) : fM D hφ α (cQ D u u') = cQ D (fU D hφ α u) (fU D hφ α u') :=
  hM_c α D.h2 (cQ_radical D hφ) u u'

omit [Fact (p ≠ 2)] in
theorem fU_bijective [Finite K] : Function.Bijective (fU D hφ α) :=
  Finite.injective_iff_bijective.mp (hU_injective α D.h2 (cQ_radical D hφ))

omit [Fact (p ≠ 2)] in
theorem fM_bijective [Finite K] : Function.Bijective (fM D hφ α) :=
  Finite.injective_iff_bijective.mp (hM_injective α D.h2 (cQ_radical D hφ))

end StepQ

/-! ### Central elements of `PM` -/

section Centre

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-- A central element of `PM` has the form `ā^n v̄^k`. -/
theorem central_PM {g : PM p} (hg : ∀ x : PM p, g * x = x * g) :
    g.e = 0 ∧ g.a.1 = 0 ∧ g.a.2.1 = 0 := by
  have h1a := congrArg (fun x : PM p => x.a.2.1) (hg w0M)
  have h1b := congrArg (fun x : PM p => x.a.2.2) (hg w0M)
  have h2a := congrArg (fun x : PM p => x.a.2.1) (hg tM)
  have h2b := congrArg (fun x : PM p => x.a.2.2) (hg tM)
  simp only [mul_a, w0M, tM, inA, inE, eAct, Prod.snd_add, Prod.fst_add, Prod.fst_zero,
    Prod.snd_zero] at h1a h1b h2a h2b
  have ht : g.e.2 = 0 := by linear_combination h1a
  have hs : g.e.1 = 0 := by
    rw [ht, tri_zero] at h1b; linear_combination h1b
  have h0 : g.a.1 = 0 := by linear_combination -h2a
  have h1 : g.a.2.1 = 0 := by
    have : tri p 1 = 0 := by simp [tri]
    rw [this, h0] at h2b; linear_combination -h2b
  exact ⟨Prod.ext hs ht, h0, h1⟩

variable {K : Type} [Field K] (ζ : K)

omit [Fact (p ≠ 2)] in
theorem repM_dU_central (g : PM p) (he : g.e = 0) (h0 : g.a.1 = 0) (h1 : g.a.2.1 = 0)
    (f : ZMod p → K) : repM (dU p) ζ g f = ζ ^ g.n.val • f := by
  funext m
  simp [repM_apply, coefM, dU_wt, he, h0, h1, show (dU p).n = 1 from rfl]

theorem repM_dV_central (c : ZMod p) (n : ℕ) (g : PM p) (he : g.e = 0) (h0 : g.a.1 = 0)
    (h1 : g.a.2.1 = 0) (f : ZMod p × ZMod p → K) :
    repM (dV p c n) ζ g f = (ζ ^ (n * g.n.val) * omg p ζ ^ (c * g.a.2.2).val) • f := by
  funext x
  simp [repM_apply, coefM, dV_wt, ell_apply, he, h0, h1, show (dV p c n).n = n from rfl,
    mul_assoc]

omit [Fact (p ≠ 2)] in
theorem aM_n : (aM : PM p).n = 1 := rfl
omit [Fact (p ≠ 2)] in
theorem aM_a : (aM : PM p).a = 0 := rfl
omit [Fact (p ≠ 2)] in
theorem aM_e : (aM : PM p).e = 0 := rfl

end Centre

/-! ### Steps 2 and 3 -/

theorem pow_natCast_val {n : ℕ} [NeZero n] {M : Type*} [Monoid M] {x : M} (hx : x ^ n = 1)
    (N : ℕ) : x ^ ((N : ZMod n)).val = x ^ N := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

section RepCentral

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {K : Type} [Field K]
  (D : QParams p K)

theorem aM_central (x : PM p) : aM * x = x * aM := by
  refine PM.ext (add_comm _ _) ?_ (by simp [aM])
  simp [aM, eAct_zero, eAct_map_zero]

theorem rhoUM_central (g : PM p) (he : g.e = 0) (h0 : g.a.1 = 0) (h1 : g.a.2.1 = 0)
    (u : UQ p K) :
    rhoUM D g u = (D.ζ ^ g.n.val • u.1, (D.ζ ^ g.n.val * omg p D.ζ ^ g.a.2.2.val) • u.2) := by
  rw [rhoUM_apply, repM_dU_central _ g he h0 h1, repM_dV_central _ 1 1 g he h0 h1, one_mul,
    one_mul]

theorem rhoMM_central (g : PM p) (he : g.e = 0) (h0 : g.a.1 = 0) (h1 : g.a.2.1 = 0)
    (x : MQ p K) :
    rhoMM D g x = ((D.ζ ^ (2 * g.n.val) * omg p D.ζ ^ (1 * g.a.2.2).val) • x.1,
      (D.ζ ^ (2 * g.n.val) * omg p D.ζ ^ (2 * g.a.2.2).val) • x.2) := by
  rw [rhoMM_apply, repM_dV_central _ 1 2 g he h0 h1, repM_dV_central _ 2 2 g he h0 h1]

/-- `ā` acts on `U` as `ζ`. -/
theorem rhoUM_aM (u : UQ p K) : rhoUM D aM u = D.ζ • u := by
  rw [rhoUM_central D aM rfl rfl rfl, aM_n, val_one_of_one_lt (one_lt_pow_gammaP p), pow_one]
  refine Prod.ext rfl ?_
  show (D.ζ * omg p D.ζ ^ (0 : ZMod p).val) • u.2 = _
  rw [ZMod.val_zero, pow_zero, mul_one]
  rfl

/-- `ā` acts on `M` as `ζ²`. -/
theorem rhoMM_aM (x : MQ p K) : rhoMM D aM x = D.ζ ^ 2 • x := by
  rw [rhoMM_central D aM rfl rfl rfl, aM_n, val_one_of_one_lt (one_lt_pow_gammaP p), mul_one]
  refine Prod.ext ?_ ?_
  · show (D.ζ ^ 2 * omg p D.ζ ^ (1 * (0 : ZMod p)).val) • x.1 = _
    rw [mul_zero, ZMod.val_zero, pow_zero, mul_one]
    rfl
  · show (D.ζ ^ 2 * omg p D.ζ ^ (2 * (0 : ZMod p)).val) • x.2 = _
    rw [mul_zero, ZMod.val_zero, pow_zero, mul_one]
    rfl

end RepCentral

section Step3

variable {p q : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] [hq : Fact q.Prime]

omit [Fact (p ≠ 2)] in
/-- `ζ^(q^m)` only depends on `m mod f`. -/
theorem zeta_pow_q_pow_mod (hpq : p ≠ q) (m : ℕ) :
    zeta p q hpq ^ q ^ m = zeta p q hpq ^ q ^ (m % fOrd p q) := by
  have hfix : ∀ a : ℕ, zeta p q hpq ^ q ^ (fOrd p q * a) = zeta p q hpq := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, zeta_pow_q_pow_fOrd]
  conv_lhs => rw [← Nat.div_add_mod m (fOrd p q), pow_add, pow_mul, hfix]

variable {hpq : p ≠ q} (D : QParams p (kF p q)) (hD : D.ζ = zeta p q hpq) (hφ : ∃ x, D.φ x ≠ 0)
  (ρ : PM p ≃* PM p) (α : Q D ≃* Q D)
  (hα : ∀ (g : PM p) (x : Q D), α (actM D g x) = actM D (ρ g) (α x))

omit [Fact (p ≠ 2)] hq in
/-- `c((f₁, 0), (a, 0)) = 0`. -/
theorem cQ_fst_fst {K : Type} [Field K] (D : QParams p K) (f₁ a : ZMod p → K) :
    cQ D (f₁, 0) (a, 0) = 0 := by
  rw [cQ_apply]
  simp only [map_zero, sub_zero]
  rfl

omit [Fact (p ≠ 2)] hq in
/-- `c((f₁, 0), u) = c((f₁, 0), (0, u₂))`. -/
theorem cQ_fst_eq {K : Type} [Field K] (D : QParams p K) (f₁ : ZMod p → K) (u : UQ p K) :
    cQ D (f₁, 0) u = cQ D (f₁, 0) (0, u.2) := by
  have e : u = (u.1, 0) + (0, u.2) := by simp
  conv_lhs => rw [e]
  rw [map_add, cQ_fst_fst, zero_add]

include hD hα in
/-- Lemma 6.7, Step 2: `ρ(ā) = ā^{q^m}` for some `m < f`, and `f_U(ζ u) = ζ^{q^m} f_U(u)`. -/
theorem step3 : ∃ m < fOrd p q,
    ρ aM = ⟨((q ^ m : ℕ) : ZMod (p ^ gammaP p)), 0, 0⟩ ∧
    ∀ u, fU D hφ α (zeta p q hpq • u) = zeta p q hpq ^ q ^ m • fU D hφ α u := by
  set g := ρ aM with hg
  have hcen : ∀ x : PM p, g * x = x * g := fun x => by
    obtain ⟨y, rfl⟩ := ρ.surjective x
    rw [hg, ← map_mul, ← map_mul, aM_central]
  obtain ⟨he, h0, h1⟩ := central_PM hcen
  set n := g.n
  set k := g.a.2.2
  set ζ := zeta p q hpq with hζdef
  set l1 : kF p q := ζ ^ n.val
  set l2 : kF p q := ζ ^ n.val * omg p ζ ^ k.val
  have hA : ∀ u : UQ p (kF p q), rhoUM D g u = (l1 • u.1, l2 • u.2) := fun u => by
    rw [rhoUM_central D g he h0 h1, hD]
  have hL : ∀ u, fU D hφ α (ζ • u) = rhoUM D g (fU D hφ α u) := fun u => by
    rw [← hD, ← rhoUM_aM D, fU_equivariant D hφ ρ α hα]
  have hsurj := (fU_bijective D hφ α).2
  -- `c(Ax, y) = c(x, Ay)`
  have hcomm : ∀ x y : UQ p (kF p q), cQ D (rhoUM D g x) y = cQ D x (rhoUM D g y) := by
    intro x y
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨u', rfl⟩ := hsurj y
    rw [← hL, ← hL, ← fM_c, ← fM_c, LinearMap.map_smul₂, map_smul (cQ D u) ζ u']
  -- `λ₁ = λ₂`
  have hl : l1 = l2 := by
    have hne : ((Pi.single 0 1 : ZMod p → kF p q), (0 : ZMod p × ZMod p → kF p q)) ≠ 0 := by
      intro h
      have := congrArg (fun u : UQ p (kF p q) => u.1 0) h
      simp at this
    obtain ⟨u', hu'⟩ : ∃ u', cQ D (Pi.single 0 1, 0) u' ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hne (cQ_radical D hφ _ hcon)
    have e := hcomm (Pi.single 0 1, 0) (0, u'.2)
    have e1 : rhoUM D g (Pi.single 0 1, 0) = l1 • ((Pi.single 0 1, 0) : UQ p (kF p q)) := by
      rw [hA]; simp
    have e2 : rhoUM D g (0, u'.2) = l2 • ((0, u'.2) : UQ p (kF p q)) := by
      rw [hA]; simp
    rw [e1, e2, LinearMap.map_smul₂, map_smul, ← cQ_fst_eq] at e
    by_contra hne'
    apply hu'
    have e3 : (l1 - l2) • cQ D (Pi.single 0 1, 0) u' = 0 := by rw [sub_smul, e, sub_self]
    exact (smul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hne')
  have hk : k = 0 := by
    have hw : IsPrimitiveRoot (omg p ζ) p := omg_isPrimitiveRoot (zeta_prim hpq)
    have hz0 : ζ ^ n.val ≠ 0 := pow_ne_zero _ (zeta_ne_zero hpq)
    refine (pow_val_eq_one_iff hw k).1 ?_
    have : ζ ^ n.val * omg p ζ ^ k.val = ζ ^ n.val * 1 := by rw [mul_one]; exact hl.symm
    exact mul_left_cancel₀ hz0 this
  -- `λ₁` is a root of the minimal polynomial of `ζ`
  have hroot : Polynomial.aeval l1 (minpoly (ZMod q) ζ) = 0 := by
    obtain ⟨u, hu⟩ := hsurj (Pi.single 0 1, 0)
    let F : UQ p (kF p q) →+ kF p q :=
      { toFun := fun v => (fU D hφ α v).1 0
        map_zero' := by simp
        map_add' := fun v w => by simp }
    have hF : ∀ v, F (ζ • v) = l1 • F v := fun v => by
      show (fU D hφ α (ζ • v)).1 0 = l1 • (fU D hφ α v).1 0
      rw [hL, hA]; rfl
    have := map_aeval_smul F hF (minpoly (ZMod q) ζ) u
    rw [minpoly.aeval, zero_smul, map_zero] at this
    have hFu : F u = 1 := by show (fU D hφ α u).1 0 = 1; rw [hu]; simp
    rw [hFu, smul_eq_mul, mul_one] at this
    exact this.symm
  obtain ⟨m', hm'⟩ := exists_pow_q_of_minpoly hpq hroot
  rw [zeta_pow_q_pow_mod hpq] at hm'
  set m := m' % fOrd p q
  have hn : n = ((q ^ m : ℕ) : ZMod (p ^ gammaP p)) := by
    apply pow_val_inj (zeta_prim hpq)
    rw [pow_natCast_val (zeta_prim hpq).pow_eq_one]
    exact hm'
  have hgeq : g = ⟨((q ^ m : ℕ) : ZMod (p ^ gammaP p)), 0, 0⟩ :=
    PM.ext hn (Prod.ext h0 (Prod.ext h1 hk)) he
  refine ⟨m, Nat.mod_lt _ (fOrd_pos hpq), hgeq, fun u => ?_⟩
  rw [hL, hA, ← hl, hm']
  rfl

include hD hα in
/-- Step 3 for `f_M`: if `ρ(ā) = ā^{q^m}`, then `f_M(ζ² x) = (ζ²)^{q^m} f_M(x)`. -/
theorem fM_zeta_sq {m : ℕ} (hm : ρ aM = ⟨((q ^ m : ℕ) : ZMod (p ^ gammaP p)), 0, 0⟩)
    (x : MQ p (kF p q)) :
    fM D hφ α (zeta p q hpq ^ 2 • x) = (zeta p q hpq ^ 2) ^ q ^ m • fM D hφ α x := by
  rw [← hD, ← rhoMM_aM D, fM_equivariant D hφ ρ α hα, hm, rhoMM_central D _ rfl rfl rfl]
  have hv : D.ζ ^ (2 * (((q ^ m : ℕ) : ZMod (p ^ gammaP p))).val) = (D.ζ ^ 2) ^ q ^ m := by
    rw [mul_comm, pow_mul, pow_natCast_val D.hζ, ← pow_mul, ← pow_mul, mul_comm]
  simp only [Prod.snd_zero, mul_zero, ZMod.val_zero, pow_zero, mul_one, hv]
  rfl

end Step3

end Adm

end OddIso

end
