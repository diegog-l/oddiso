module

public import OddIso.Adm.Model
public import OddIso.Field
public import OddIso.HomH

@[expose] public section

/-!
# M5: Lemma 4.6 (`lem:Abar`), Steps 2 and 3

Let `α ∈ Aut(Q)` with `α(g·x) = ρ(g)·α(x)` (Step 1, `abar_iff`, read on the model `PM`).

* Step 2 (`hU`, `hM`): `α` induces additive bijections `f` of `U = Q/M` and `f_M` of
  `M = Z(Q)` with `f_M(c(u,u')) = c(f u, f u')`, equivariant along `ρ`. This part is generic
  in `Heis c` (it only uses `Z(Heis c) = M` and the commutator formula).
* Field facts about `k = 𝔽_{q²}`: an element fixed by Frobenius lies in `𝔽_q`; `ζ ∉ 𝔽_q`;
  every `λ ∈ k` is `x + yζ` with `x, y ∈ 𝔽_q`.
-/

noncomputable section

namespace OddIso

namespace Adm

/-! ### Step 2, generic -/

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

/-- Step 2: the map induced on `U = Q/M`. -/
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

/-- Step 2: the map induced on `M = Z(Q)`. -/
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

/-- Step 2: `f_M(c(u, u')) = c(f u, f u')`. -/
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

/-! ### Step 2 for `Q D` on the model -/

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

/-! ### The field `k = 𝔽_{q²}` over `𝔽_q` -/

section FieldFacts

variable {q : ℕ} [hq : Fact q.Prime]

/-- An element of `k` fixed by Frobenius lies in `𝔽_q`. -/
theorem mem_range_of_pow_q {x : kF q} (hx : x ^ q = x) :
    x ∈ Set.range (algebraMap (ZMod q) (kF q)) := by
  classical
  by_contra hne
  set P : Polynomial (kF q) := Polynomial.X ^ q - Polynomial.X
  have hq1 : 1 < q := hq.out.one_lt
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
  have hroot : ∀ y : kF q, y ^ q = y → y ∈ P.roots.toFinset := fun y hy => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, hy]
  let S : Finset (kF q) := insert x (Finset.univ.image (algebraMap (ZMod q) (kF q)))
  have hS : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hroot _ hx
    · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hy
      exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hcard : S.card = q + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      (algebraMap (ZMod q) (kF q)).injective, Finset.card_univ, ZMod.card]
    intro hmem
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hmem
    exact hne ⟨d, rfl⟩
  have h1 := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' P))
  rw [hcard, Polynomial.natDegree_X_pow_sub_X hq1] at h1
  omega

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-- `ζ ∉ 𝔽_q`. -/
theorem zeta_not_mem (hpq : p ^ gammaP p ∣ q + 1) (d : ZMod q) :
    zeta hpq ≠ algebraMap (ZMod q) (kF q) d := by
  intro h
  apply omg_not_mem hpq (d ^ p ^ (gammaP p - 1))
  rw [omg, h, map_pow]

/-- `{1, ζ}` spans `k` over `𝔽_q`: every `λ` is `x + yζ`. -/
theorem exists_eq_add_mul_zeta (hpq : p ^ gammaP p ∣ q + 1) (l : kF q) :
    ∃ x y : ZMod q, l = algebraMap (ZMod q) (kF q) x + algebraMap (ZMod q) (kF q) y * zeta hpq := by
  let F : ZMod q × ZMod q → kF q := fun xy =>
    algebraMap (ZMod q) (kF q) xy.1 + algebraMap (ZMod q) (kF q) xy.2 * zeta hpq
  have hinj : Function.Injective F := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [F] at h
    by_cases hy : y = y'
    · subst hy
      have : algebraMap (ZMod q) (kF q) x = algebraMap (ZMod q) (kF q) x' := by
        linear_combination h
      rw [(algebraMap (ZMod q) (kF q)).injective this]
    · exfalso
      have hy' : (y - y' : ZMod q) ≠ 0 := sub_ne_zero.2 hy
      apply zeta_not_mem hpq ((x' - x) / (y - y'))
      have hne : algebraMap (ZMod q) (kF q) (y - y') ≠ 0 := by
        rwa [map_ne_zero]
      rw [map_div₀, eq_div_iff hne, map_sub, map_sub]
      linear_combination h
  have hcard : Nat.card (ZMod q × ZMod q) = Nat.card (kF q) := by
    rw [Nat.card_prod, Nat.card_zmod, card_kF]; ring
  have hsurj := (Function.Injective.bijective_of_nat_card_le hinj hcard.ge).2
  obtain ⟨⟨x, y⟩, h⟩ := hsurj l
  exact ⟨x, y, h.symm⟩

end FieldFacts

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

/-! ### Step 3 -/

section Step3

variable {p q : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] [hq : Fact q.Prime]

/-- Additive maps are `𝔽_q`-linear. -/
theorem addHom_algebraMap_smul {V W : Type} [AddCommGroup V] [Module (kF q) V] [AddCommGroup W]
    [Module (kF q) W] (f : V →+ W) (d : ZMod q) (v : V) :
    f (algebraMap (ZMod q) (kF q) d • v) = algebraMap (ZMod q) (kF q) d • f v := by
  rw [← ZMod.natCast_zmod_val d, map_natCast, Nat.cast_smul_eq_nsmul, map_nsmul,
    Nat.cast_smul_eq_nsmul]

theorem frob_algebraMap (d : ZMod q) :
    (algebraMap (ZMod q) (kF q) d) ^ q = algebraMap (ZMod q) (kF q) d := by
  rw [← map_pow, ZMod.pow_card]

variable (hpq : p ^ gammaP p ∣ q + 1)

omit [Fact (p ≠ 2)] in
theorem zeta_ne_zero : zeta hpq ≠ 0 :=
  (zeta_prim hpq).ne_zero (pow_ne_zero _ hp.out.ne_zero)

omit [Fact (p ≠ 2)] in
/-- `τ = ζ + ζ⁻¹ ∈ 𝔽_q`. -/
theorem exists_trace : ∃ d : ZMod q, algebraMap (ZMod q) (kF q) d = zeta hpq + (zeta hpq)⁻¹ := by
  obtain ⟨d, hd⟩ := mem_range_of_pow_q (x := zeta hpq + (zeta hpq)⁻¹) (by
    rw [add_pow_char, inv_pow, zeta_pow_q, inv_inv, add_comm])
  exact ⟨d, hd⟩

omit [Fact (p ≠ 2)] in
/-- A root of `X² - τX + 1` is `ζ` or `ζ⁻¹`. -/
theorem eq_zeta_or_inv {l : kF q}
    (h : l ^ 2 - (zeta hpq + (zeta hpq)⁻¹) * l + 1 = 0) : l = zeta hpq ∨ l = (zeta hpq)⁻¹ := by
  have h0 := zeta_ne_zero hpq
  have : (l - zeta hpq) * (l - (zeta hpq)⁻¹) = 0 := by
    rw [← h]; field_simp; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (sub_eq_zero.1 h1)

omit [Fact (p ≠ 2)] in
theorem zeta_eq_pow_one : zeta hpq = zeta hpq ^ ((1 : ZMod (p ^ gammaP p)).val) := by
  rw [val_one_of_one_lt (one_lt_pow_gammaP p), pow_one]

omit [Fact (p ≠ 2)] in
theorem zeta_inv_eq : (zeta hpq)⁻¹ = zeta hpq ^ ((-1 : ZMod (p ^ gammaP p)).val) := by
  have hz := zeta_prim hpq
  rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (zeta_ne_zero hpq)]
  have e : zeta hpq ^ ((-1 : ZMod (p ^ gammaP p)).val) * zeta hpq ^ ((1 : ZMod (p ^ gammaP p)).val)
      = 1 := by rw [← pow_val_add hz.pow_eq_one, neg_add_cancel, ZMod.val_zero, pow_zero]
  rwa [← zeta_eq_pow_one hpq] at e

omit [Fact (p ≠ 2)] in
/-- `ζ^n ∈ {ζ, ζ⁻¹}` forces `n = ±1`. -/
theorem eq_one_or_neg_one {n : ZMod (p ^ gammaP p)}
    (h : zeta hpq ^ n.val = zeta hpq ∨ zeta hpq ^ n.val = (zeta hpq)⁻¹) : n = 1 ∨ n = -1 := by
  rcases h with h | h
  · left
    exact pow_val_inj (zeta_prim hpq) (h.trans (zeta_eq_pow_one hpq))
  · right
    exact pow_val_inj (zeta_prim hpq) (h.trans (zeta_inv_eq hpq))

/-- `ω^k ≠ ζ^{±2}`. -/
theorem omg_pow_ne (k : ZMod p) (h : omg p (zeta hpq) ^ k.val = zeta hpq ^ 2 ∨
    omg p (zeta hpq) ^ k.val = ((zeta hpq)⁻¹) ^ 2) : False := by
  have hz := zeta_prim hpq
  have hw : omg p (zeta hpq) ^ p = 1 := omg_pow_p p hz.pow_eq_one
  have h1 : zeta hpq ^ (2 * p) = 1 := by
    rcases h with h | h
    · rw [pow_mul, ← h, ← pow_mul, mul_comm, pow_mul, hw, one_pow]
    · have : ((zeta hpq)⁻¹) ^ (2 * p) = 1 := by
        rw [pow_mul, ← h, ← pow_mul, mul_comm, pow_mul, hw, one_pow]
      rwa [inv_pow, inv_eq_one] at this
  have hd := hz.pow_eq_one_iff_dvd _ |>.1 h1
  have h3 : 3 ≤ p := three_le_p p
  have hle := Nat.le_of_dvd (by positivity) hd
  have : p ^ 2 ≤ p ^ gammaP p := Nat.pow_le_pow_right hp.out.pos (two_le_gammaP p)
  nlinarith

theorem aM_central (x : PM p) : aM * x = x * aM := by
  refine PM.ext (add_comm _ _) ?_ (by simp [aM])
  simp [aM, eAct_zero, eAct_map_zero]

variable {hpq} (D : QParams p (kF q)) (hD : D.ζ = zeta hpq) (hφ : ∃ x, D.φ x ≠ 0)
  (ρ : PM p ≃* PM p) (α : Q D ≃* Q D)
  (hα : ∀ (g : PM p) (x : Q D), α (actM D g x) = actM D (ρ g) (α x))

theorem rhoUM_central (g : PM p) (he : g.e = 0) (h0 : g.a.1 = 0) (h1 : g.a.2.1 = 0)
    (u : UQ p (kF q)) :
    rhoUM D g u = (D.ζ ^ g.n.val • u.1, (D.ζ ^ g.n.val * omg p D.ζ ^ g.a.2.2.val) • u.2) := by
  rw [rhoUM_apply, repM_dU_central _ g he h0 h1, repM_dV_central _ 1 1 g he h0 h1, one_mul,
    one_mul]

include hD in
theorem rhoUM_aM (u : UQ p (kF q)) : rhoUM D aM u = zeta hpq • u := by
  rw [rhoUM_central D aM rfl rfl rfl, aM_n, val_one_of_one_lt (one_lt_pow_gammaP p), pow_one,
    hD]
  refine Prod.ext rfl ?_
  show (zeta hpq * omg p (zeta hpq) ^ (0 : ZMod p).val) • u.2 = _
  rw [ZMod.val_zero, pow_zero, mul_one]
  rfl

include hD hα in
/-- Lemma 4.6, Step 3: `ρ(ā) = ā^ε` with `ε = ±1`, and `f(ζ u) = ζ^ε f(u)`. -/
theorem step3 [Finite (kF q)] : ∃ n : ZMod (p ^ gammaP p), (n = 1 ∨ n = -1) ∧ ρ aM = ⟨n, 0, 0⟩ ∧
    ∀ u, fU D hφ α (zeta hpq • u) = zeta hpq ^ n.val • fU D hφ α u := by
  set g := ρ aM with hg
  have hcen : ∀ x : PM p, g * x = x * g := fun x => by
    obtain ⟨y, rfl⟩ := ρ.surjective x
    rw [hg, ← map_mul, ← map_mul, aM_central]
  obtain ⟨he, h0, h1⟩ := central_PM hcen
  set n := g.n
  set k := g.a.2.2
  have hL : ∀ u, fU D hφ α (zeta hpq • u) = rhoUM D g (fU D hφ α u) := fun u => by
    rw [← rhoUM_aM D hD, fU_equivariant D hφ ρ α hα]
  obtain ⟨d, hd⟩ := exists_trace hpq
  have hz0 := zeta_ne_zero hpq
  -- the quadratic relation
  have hq0 : ∀ u : UQ p (kF q),
      rhoUM D g (rhoUM D g (fU D hφ α u)) - (zeta hpq + (zeta hpq)⁻¹) • rhoUM D g (fU D hφ α u)
        + fU D hφ α u = 0 := fun u => by
    have h3 : zeta hpq * zeta hpq - (zeta hpq + (zeta hpq)⁻¹) * zeta hpq + 1 = 0 := by
      field_simp; ring
    have e : (zeta hpq * zeta hpq - (zeta hpq + (zeta hpq)⁻¹) * zeta hpq + 1) • u = 0 := by
      rw [h3, zero_smul]
    rw [add_smul, sub_smul, one_smul, ← smul_smul, ← smul_smul] at e
    have := congrArg (fU D hφ α) e
    rw [map_add, map_sub, ← hd, addHom_algebraMap_smul, hd, hL, hL, map_zero] at this
    exact this
  have hsurj := (fU_bijective D hφ α).2
  -- eigenvalue on `U₁`
  have hl1 : (zeta hpq ^ n.val) ^ 2 - (zeta hpq + (zeta hpq)⁻¹) * zeta hpq ^ n.val + 1 = 0 := by
    obtain ⟨u, hu⟩ := hsurj (Pi.single 0 1, 0)
    have := congrArg (fun w : UQ p (kF q) => w.1 0) (hq0 u)
    simp only [hu, rhoUM_central D g he h0 h1, Prod.smul_mk, Prod.fst_add, Prod.fst_sub,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, Prod.fst_zero, Pi.zero_apply, hD] at this
    linear_combination this
  have hl2 : (zeta hpq ^ n.val * omg p (zeta hpq) ^ k.val) ^ 2 - (zeta hpq + (zeta hpq)⁻¹) *
      (zeta hpq ^ n.val * omg p (zeta hpq) ^ k.val) + 1 = 0 := by
    obtain ⟨u, hu⟩ := hsurj (0, Pi.single 0 1)
    have := congrArg (fun w : UQ p (kF q) => w.2 0) (hq0 u)
    simp only [hu, rhoUM_central D g he h0 h1, Prod.smul_mk, Prod.snd_add, Prod.snd_sub,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, Prod.snd_zero, Pi.zero_apply, hD] at this
    linear_combination this
  have e1 := eq_zeta_or_inv hpq hl1
  have e2 := eq_zeta_or_inv hpq hl2
  have hk : k = 0 := by
    have hw : IsPrimitiveRoot (omg p (zeta hpq)) p := omg_isPrimitiveRoot (zeta_prim hpq)
    have hzn : zeta hpq ^ n.val ≠ 0 := pow_ne_zero _ hz0
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · rw [e1] at e2
      exact (pow_val_eq_one_iff hw k).1 (by
        have := e2.trans (mul_one _).symm; exact mul_left_cancel₀ hz0 this)
    · exfalso; apply omg_pow_ne hpq k; right
      rw [e1] at e2
      field_simp at e2 ⊢
      linear_combination e2
    · exfalso; apply omg_pow_ne hpq k; left
      rw [e1] at e2
      field_simp at e2 ⊢
      linear_combination e2
    · rw [e1] at e2
      exact (pow_val_eq_one_iff hw k).1 (by
        have := e2.trans (mul_one _).symm; exact mul_left_cancel₀ (inv_ne_zero hz0) this)
  have hgeq : g = ⟨n, 0, 0⟩ := PM.ext rfl (Prod.ext h0 (Prod.ext h1 hk)) he
  refine ⟨n, eq_one_or_neg_one hpq e1, hgeq, fun u => ?_⟩
  rw [hL, hgeq, rhoUM_central D _ rfl rfl rfl, hD]
  refine Prod.ext rfl ?_
  show ((zeta hpq) ^ n.val * omg p (zeta hpq) ^ (0 : ZMod p).val) • (fU D hφ α u).2 = _
  rw [ZMod.val_zero, pow_zero, mul_one]
  rfl

end Step3

end Adm

end OddIso

end
