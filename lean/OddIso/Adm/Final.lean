module

public import OddIso.Adm.Explicit
public import OddIso.Adm.Steps

@[expose] public section

/-!
# M5: Theorem 5.8 (`thm:explicit`): `(P̄, Q(D₀))` is admissible

Given `ρ ∈ Aut(PM)` and `α ∈ Aut(Q)` with `α(g·x) = ρ(g)·α(x)`, Step 3 (`step3`) gives
`ρ(ā) = ā^ε` with `ε = ±1`.

* `ε = 1`: the additive maps `f = fU`, `f_M = fM` commute with `ζ` (via `ā`, resp. `ā` acting
  as `ζ²` on `M`), hence are `k`-linear (`{1, ζ}` spans `k` over `𝔽_q`). They preserve the
  blocks (`v̄`-eigenvalues), so they give intertwining data fixing `(φ₀, Φ₀)` (`interOfMaps`),
  and `ρ` is inner (`inner_of_inter`).
* `ε = -1`: compose with `ρ₋ : (n, a, e) ↦ (-n, -a, e)` and the coordinatewise Frobenius
  (`frobF`), which intertwines `g` with `ρ₋(g)` because `ζ^q = ζ⁻¹`. This gives data for
  `ρ.trans ρ₋ = ρ₋ ∘ ρ` carrying `(φ₀, Φ₀)` to `(φ₀, Fr Φ₀)` with `(Fr Φ₀)^(n, b) = Ψ(-n, b)`, which is
  impossible (`false_of_inter_frob`).
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### Block maps from linear intertwiners -/

section Blocks

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))

local notation "ω" => omg p ζ

variable (ζ) in
/-- The action of `PM` on `M = T₁ ⊕ T₂`. -/
def actMM (g : PM p) (x : MQ p K) : MQ p K := (repM (dV p 1 2) ζ g x.1, repM (dV p 2 2) ζ g x.2)

omit [Fact (p ≠ 2)] in
theorem blocks_of_eigen {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (G : A × B →ₗ[K] A × B) {l1 l2 : K} (hl : l1 ≠ l2)
    (h : ∀ x y, G (l1 • x, l2 • y) = (l1 • (G (x, y)).1, l2 • (G (x, y)).2)) :
    (∀ x, (G (x, 0)).2 = 0) ∧ (∀ y, (G (0, y)).1 = 0) := by
  constructor
  · intro x
    have e := congrArg Prod.snd (h x 0)
    rw [smul_zero, show ((l1 • x, (0 : B)) : A × B) = l1 • (x, 0) by simp, map_smul] at e
    simp only [Prod.smul_snd] at e
    have : (l1 - l2) • (G (x, 0)).2 = 0 := by rw [sub_smul, e, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl)
  · intro y
    have e := congrArg Prod.fst (h 0 y)
    rw [smul_zero, show (((0 : A), l2 • y) : A × B) = l2 • (0, y) by simp, map_smul] at e
    simp only [Prod.smul_fst] at e
    have : (l1 - l2) • (G (0, y)).1 = 0 := by rw [sub_smul, ← e, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl)

theorem repM_dV_vM (c : ZMod p) (n : ℕ) (f : ZMod p × ZMod p → K) :
    repM (dV p c n) ζ vM f = ω ^ (c * 1).val • f := by
  rw [repM_dV_central ζ c n vM rfl rfl rfl]
  simp [vM, inA]

include hζ in
theorem interM_blocks {ρ : PM p ≃* PM p} {F : UQ p K →ₗ[K] UQ p K} (hF : IsInter (ζ := ζ) ρ F)
    (G : MQ p K →ₗ[K] MQ p K) (hG : ∀ g x, G (actMM ζ g x) = actMM ζ (ρ g) (G x)) :
    (∀ x, (G (x, 0)).2 = 0) ∧ (∀ y, (G (0, y)).1 = 0) := by
  have hω := omg_isPrimitiveRoot hζ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine blocks_of_eigen G (l1 := ω ^ ((1 : ZMod p) * 1).val) (l2 := ω ^ ((2 : ZMod p) * 1).val)
    (fun h => ?_) (fun x y => ?_)
  · have := pow_val_inj hω h
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination -this)
  · have := hG vM (x, y)
    rw [rho_vM hζ hF] at this
    simp only [actMM, repM_dV_vM] at this
    exact this

include hζ in
/-- Intertwining data from linear intertwiners `F : U → U`, `G : M → M` compatible with the
commutator maps. -/
def interOfMaps {ρ : PM p ≃* PM p} {φ φ' : ZMod p → K} {Φ Φ' : ZMod p × ZMod p → K}
    (F : UQ p K →ₗ[K] UQ p K) (G : MQ p K →ₗ[K] MQ p K) (hF : IsInter (ζ := ζ) ρ F)
    (hGi : Function.Injective G) (hG : ∀ g x, G (actMM ζ g x) = actMM ζ (ρ g) (G x))
    (hc : ∀ u u' : UQ p K,
      G (piMap p K φ u.1 u'.2 - piMap p K φ u'.1 u.2, sigmaMap p K Φ u.2 u'.2) =
        (piMap p K φ' (F u).1 (F u').2 - piMap p K φ' (F u').1 (F u).2,
          sigmaMap p K Φ' (F u).2 (F u').2)) :
    Inter ζ ρ φ φ' Φ Φ' where
  F1 := (LinearMap.fst K _ _).comp (F.comp (LinearMap.inl K _ _))
  F2 := (LinearMap.snd K _ _).comp (F.comp (LinearMap.inr K _ _))
  G1 := (LinearMap.fst K _ _).comp (G.comp (LinearMap.inl K _ _))
  G2 := (LinearMap.snd K _ _).comp (G.comp (LinearMap.inr K _ _))
  i1 f f' h := by
    have e : F (f, 0) = F (f', 0) :=
      Prod.ext h (by rw [inter_fst hζ hF, inter_fst hζ hF])
    exact congrArg Prod.fst (hF.1 e)
  i2 f f' h := by
    have e : F (0, f) = F (0, f') :=
      Prod.ext (by rw [inter_snd hζ hF, inter_snd hζ hF]) h
    exact congrArg Prod.snd (hF.1 e)
  j1 f f' h := by
    have e : G (f, 0) = G (f', 0) :=
      Prod.ext h (by rw [(interM_blocks hζ hF G hG).1, (interM_blocks hζ hF G hG).1])
    exact congrArg Prod.fst (hGi e)
  j2 f f' h := by
    have e : G (0, f) = G (0, f') :=
      Prod.ext (by rw [(interM_blocks hζ hF G hG).2, (interM_blocks hζ hF G hG).2]) h
    exact congrArg Prod.snd (hGi e)
  h1 g f := by
    have := congrArg Prod.fst (hF.2 g (f, 0))
    simp only [actU, repM_zero] at this
    exact this
  h2 g f := by
    have := congrArg Prod.snd (hF.2 g (0, f))
    simp only [actU, repM_zero] at this
    exact this
  k1 g f := by
    have := congrArg Prod.fst (hG g (f, 0))
    simp only [actMM, repM_zero] at this
    exact this
  k2 g f := by
    have := congrArg Prod.snd (hG g (0, f))
    simp only [actMM, repM_zero] at this
    exact this
  hπ f₁ f₂ := by
    have := congrArg Prod.fst (hc (f₁, 0) (0, f₂))
    simp only [inter_fst hζ hF, inter_snd hζ hF, map_zero, LinearMap.zero_apply, sub_zero] at this
    exact this
  hσ f f' := by
    have := congrArg Prod.snd (hc (0, f) (0, f'))
    simp only [map_zero, LinearMap.zero_apply, sub_zero] at this
    exact this

end Blocks

/-! ### `ρ₋` -/

section RhoNeg

/-- `ρ₋ : (n, a, e) ↦ (-n, -a, e)`. -/
def negFun (x : PM p) : PM p := ⟨-x.n, -x.a, x.e⟩

/-- `ρ₋`. -/
def rhoNeg : PM p ≃* PM p :=
  mkAut negFun negFun
    (fun x y => PM.ext (show -(x.n + y.n) = -x.n + -y.n by abel)
      (show -(x.a + eAct p x.e y.a) = -x.a + eAct p x.e (-y.a) by rw [eAct_map_neg]; abel) rfl)
    (fun x => PM.ext (neg_neg _) (neg_neg _) rfl) (fun x => PM.ext (neg_neg _) (neg_neg _) rfl)

theorem rhoNeg_apply (x : PM p) : rhoNeg x = ⟨-x.n, -x.a, x.e⟩ := rfl

end RhoNeg

/-! ### Over `k = 𝔽_{q²}` -/

section Final

variable {q : ℕ} [hq : Fact q.Prime] (hpq : p ^ gammaP p ∣ q + 1)

/-- An additive map commuting with `ζ` is `k`-linear. -/
theorem smul_of_comm_zeta {V W : Type} [AddCommGroup V] [Module (kF q) V] [AddCommGroup W]
    [Module (kF q) W] (f : V →+ W) (hf : ∀ v, f (zeta hpq • v) = zeta hpq • f v) (l : kF q)
    (v : V) : f (l • v) = l • f v := by
  obtain ⟨x, y, rfl⟩ := exists_eq_add_mul_zeta hpq l
  rw [add_smul, map_add, addHom_algebraMap_smul, mul_smul, addHom_algebraMap_smul, hf, add_smul,
    mul_smul]

/-- Commuting with `ζ²` implies commuting with `ζ` (`ζ` has odd order). -/
theorem comm_zeta_of_sq {V W : Type} [AddCommGroup V] [Module (kF q) V] [AddCommGroup W]
    [Module (kF q) W] (f : V →+ W) (hf : ∀ v, f (zeta hpq ^ 2 • v) = zeta hpq ^ 2 • f v) (v : V) :
    f (zeta hpq • v) = zeta hpq • f v := by
  have hpow : ∀ (m : ℕ) v, f ((zeta hpq ^ 2) ^ m • v) = (zeta hpq ^ 2) ^ m • f v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih => intro v; rw [pow_succ, mul_smul, ih, hf, ← mul_smul]
  have hodd : Odd (p ^ gammaP p) := (hp.out.odd_of_ne_two Fact.out).pow
  obtain ⟨m, hm⟩ := hodd
  have hz : (zeta hpq ^ 2) ^ (m + 1) = zeta hpq := by
    rw [← pow_mul, show 2 * (m + 1) = p ^ gammaP p + 1 by omega, pow_succ,
      (zeta_prim hpq).pow_eq_one, one_mul]
  rw [← hz]
  exact hpow _ v

theorem actU_aM (u : UQ p (kF q)) : actU (zeta hpq) aM u = zeta hpq • u := by
  refine Prod.ext ?_ ?_
  · show repM (dU p) (zeta hpq) aM u.1 = zeta hpq • u.1
    rw [repM_dU_central _ aM rfl rfl rfl, aM_n, val_one_of_one_lt (one_lt_pow_gammaP p), pow_one]
  · show repM (dV p 1 1) (zeta hpq) aM u.2 = zeta hpq • u.2
    rw [repM_dV_central _ 1 1 aM rfl rfl rfl, aM_n, val_one_of_one_lt (one_lt_pow_gammaP p)]
    simp [aM]

theorem actMM_aM (x : MQ p (kF q)) : actMM (zeta hpq) aM x = zeta hpq ^ 2 • x := by
  refine Prod.ext ?_ ?_
  · show repM (dV p 1 2) (zeta hpq) aM x.1 = zeta hpq ^ 2 • x.1
    rw [repM_dV_central _ 1 2 aM rfl rfl rfl, aM_n, val_one_of_one_lt (one_lt_pow_gammaP p)]
    simp [aM]
  · show repM (dV p 2 2) (zeta hpq) aM x.2 = zeta hpq ^ 2 • x.2
    rw [repM_dV_central _ 2 2 aM rfl rfl rfl, aM_n, val_one_of_one_lt (one_lt_pow_gammaP p)]
    simp [aM]

theorem lin_of_equivU (f : UQ p (kF q) →+ UQ p (kF q)) {ρ : PM p ≃* PM p} (ha : ρ aM = aM)
    (hf : ∀ g u, f (actU (zeta hpq) g u) = actU (zeta hpq) (ρ g) (f u)) (l : kF q)
    (u : UQ p (kF q)) : f (l • u) = l • f u :=
  smul_of_comm_zeta hpq f (fun v => by rw [← actU_aM hpq, hf, ha, actU_aM hpq]) l u

theorem lin_of_equivM (f : MQ p (kF q) →+ MQ p (kF q)) {ρ : PM p ≃* PM p} (ha : ρ aM = aM)
    (hf : ∀ g x, f (actMM (zeta hpq) g x) = actMM (zeta hpq) (ρ g) (f x)) (l : kF q)
    (x : MQ p (kF q)) : f (l • x) = l • f x :=
  smul_of_comm_zeta hpq f
    (comm_zeta_of_sq hpq f (fun v => by rw [← actMM_aM hpq, hf, ha, actMM_aM hpq])) l x

/-- An additive map that is `k`-linear, as a linear map. -/
def linOf {V W : Type} [AddCommGroup V] [Module (kF q) V] [AddCommGroup W] [Module (kF q) W]
    (f : V →+ W) (h : ∀ (l : kF q) v, f (l • v) = l • f v) : V →ₗ[kF q] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := h

/-! #### Frobenius -/

variable (q) in
/-- The coordinatewise Frobenius. -/
def frobF (ι : Type) : (ι → kF q) →+ (ι → kF q) :=
  (frobenius (kF q) q).toAddMonoidHom.compLeft ι

theorem frobF_apply {ι : Type} (f : ι → kF q) (y : ι) :
    frobF q ι f y = frobenius (kF q) q (f y) := rfl

theorem frobF_injective (ι : Type) : Function.Injective (frobF q ι) := fun f f' h =>
  funext fun y => frobenius_inj (kF q) q (congrFun h y)

omit [Fact (p ≠ 2)] in
theorem pow_q_val {N : ℕ} [NeZero N] {ξ : kF q} (hN : ξ ^ N = 1) (hξ : ξ ^ q = ξ⁻¹)
    (m : ZMod N) : (ξ ^ m.val) ^ q = ξ ^ (-m).val := by
  have h1 := pow_val_add hN (-m) m
  rw [neg_add_cancel, ZMod.val_zero, pow_zero] at h1
  rw [← pow_mul, mul_comm m.val q, pow_mul, hξ, inv_pow]
  exact (eq_inv_of_mul_eq_one_left h1.symm).symm

omit [Fact (p ≠ 2)] in
theorem omg_pow_q : omg p (zeta hpq) ^ q = (omg p (zeta hpq))⁻¹ := by
  rw [omg, ← pow_mul, mul_comm, pow_mul, zeta_pow_q, inv_pow]

theorem frob_coefM {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι) (g : PM p) (y : ι) :
    frobenius (kF q) q (coefM Dm (zeta hpq) g y) = coefM Dm (zeta hpq) (rhoNeg g) y := by
  have : NeZero (p ^ gammaP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hζ1 : zeta hpq ^ p ^ gammaP p = 1 := (zeta_prim hpq).pow_eq_one
  rw [frobenius_def, coefM, coefM, mul_pow, rhoNeg_apply]
  dsimp only
  rw [map_neg, ← pow_q_val (omg_pow_p p hζ1) (omg_pow_q hpq), mul_comm Dm.n, pow_mul,
    mul_comm Dm.n, pow_mul, ← pow_q_val hζ1 (zeta_pow_q hpq), pow_right_comm]

theorem frob_repM {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι) (g : PM p) (f : ι → kF q) :
    frobF q ι (repM Dm (zeta hpq) g f) = repM Dm (zeta hpq) (rhoNeg g) (frobF q ι f) := by
  funext y
  rw [frobF_apply, repM_apply, repM_apply, map_mul, frob_coefM]
  rfl

omit [Fact (p ≠ 2)] in
theorem frobF_piMap (φ : ZMod p → kF q) (f₁ : ZMod p → kF q) (f₂ : ZMod p × ZMod p → kF q) :
    frobF q _ (piMap p (kF q) φ f₁ f₂) =
      piMap p (kF q) (frobF q _ φ) (frobF q _ f₁) (frobF q _ f₂) := by
  funext y
  simp only [frobF_apply, piMap_apply, map_sum, map_mul]

omit [Fact (p ≠ 2)] in
theorem frobF_sigmaMap (Φ f f' : ZMod p × ZMod p → kF q) :
    frobF q _ (sigmaMap p (kF q) Φ f f') =
      sigmaMap p (kF q) (frobF q _ Φ) (frobF q _ f) (frobF q _ f') := by
  funext y
  simp only [frobF_apply, sigmaMap_apply, map_sum, map_mul]

omit [Fact (p ≠ 2)] in
theorem frobF_phi0 : frobF q _ (phi0 p (kF q)) = phi0 p (kF q) := by
  funext x
  rw [frobF_apply]
  unfold phi0
  split_ifs <;> simp

omit [Fact (p ≠ 2)] in
theorem frob_Psi (y : ZMod p × ZMod p) : frobenius (kF q) q (Psi (kF q) y) = Psi (kF q) y := by
  unfold Psi
  rw [map_sub]
  split_ifs <;> simp

omit [Fact (p ≠ 2)] in
theorem frobF_Phi0 :
    frobF q _ (Phi0 (zeta hpq)) = fourInv (omg p (zeta hpq)) (fun y : ZMod p × ZMod p => Psi (kF q) (-y.1, y.2)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hζ1 : zeta hpq ^ p ^ gammaP p = 1 := (zeta_prim hpq).pow_eq_one
  funext y
  rw [frobF_apply, Phi0, fourInv_apply, fourInv_apply, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun n => ?_)
  simp only [Equiv.neg_apply, map_mul, neg_neg, frob_Psi]
  rw [frobenius_def, pow_q_val (omg_pow_p p hζ1) (omg_pow_q hpq)]
  congr 2
  ring

/-- The explicit parameters `D₀ = (ζ, φ₀, Φ₀)`. -/
def D0 : QParams p (kF q) where
  ζ := zeta hpq
  hζ := (zeta_prim hpq).pow_eq_one
  φ := phi0 p (kF q)
  Φ := Phi0 (zeta hpq)
  hΦ := Phi0_neg
  h2 := two_ne_zero_kF hpq

/-- Theorem 5.8 (`thm:explicit`): `(P̄, Q(D₀))` is admissible. -/
theorem admissible_D0 : Admissible p (actQ (D0 hpq)) := by
  have hζ := zeta_prim hpq
  have hφ : ∃ x, (D0 hpq).φ x ≠ 0 :=
    ⟨0, by
      show phi0 p (kF q) 0 ≠ 0
      rw [phi0_eq_one (Or.inl rfl)]; exact one_ne_zero⟩
  refine admissible_of_PM (D0 hpq) (card_Q (D0 hpq) (card_kF q)) (p_ne_q hpq) fun ρ α hα => ?_
  obtain ⟨n, hn, hρa, -⟩ := step3 (hpq := hpq) (D0 hpq) rfl hφ ρ α hα
  have hU : ∀ g u, fU (D0 hpq) hφ α (actU (zeta hpq) g u) =
      actU (zeta hpq) (ρ g) (fU (D0 hpq) hφ α u) := fun g u => by
    have := fU_equivariant (D0 hpq) hφ ρ α hα g u
    rwa [rhoUM_apply, rhoUM_apply] at this
  have hM : ∀ g x, fM (D0 hpq) hφ α (actMM (zeta hpq) g x) =
      actMM (zeta hpq) (ρ g) (fM (D0 hpq) hφ α x) := fun g x => by
    have := fM_equivariant (D0 hpq) hφ ρ α hα g x
    rwa [rhoMM_apply, rhoMM_apply] at this
  have hc : ∀ u u' : UQ p (kF q),
      fM (D0 hpq) hφ α (piMap p (kF q) (phi0 p (kF q)) u.1 u'.2 -
        piMap p (kF q) (phi0 p (kF q)) u'.1 u.2, sigmaMap p (kF q) (Phi0 (zeta hpq)) u.2 u'.2) =
      (piMap p (kF q) (phi0 p (kF q)) (fU (D0 hpq) hφ α u).1 (fU (D0 hpq) hφ α u').2 -
        piMap p (kF q) (phi0 p (kF q)) (fU (D0 hpq) hφ α u').1 (fU (D0 hpq) hφ α u).2,
        sigmaMap p (kF q) (Phi0 (zeta hpq)) (fU (D0 hpq) hφ α u).2 (fU (D0 hpq) hφ α u').2) :=
    fun u u' => fM_c (D0 hpq) hφ α u u'
  rcases hn with rfl | rfl
  · -- `ε = 1`
    have ha : ρ aM = aM := hρa
    let F := linOf (fU (D0 hpq) hφ α) (lin_of_equivU hpq _ ha hU)
    let G := linOf (fM (D0 hpq) hφ α) (lin_of_equivM hpq _ ha hM)
    have hF : IsInter (ζ := zeta hpq) ρ F := ⟨(fU_bijective _ hφ α).1, hU⟩
    exact inner_of_inter hζ ha (interOfMaps hζ F G hF (fM_bijective _ hφ α).1 hM hc)
  · -- `ε = -1`
    exfalso
    let ρ' := ρ.trans rhoNeg
    have ha : ρ' aM = aM := by
      show rhoNeg (ρ aM) = aM
      rw [hρa, rhoNeg_apply]
      refine PM.ext (neg_neg _) ?_ rfl
      show -(0 : ZMod p × ZMod p × ZMod p) = 0
      exact neg_zero
    let frU : UQ p (kF q) →+ UQ p (kF q) := (frobF q _).prodMap (frobF q _)
    let frM : MQ p (kF q) →+ MQ p (kF q) := (frobF q _).prodMap (frobF q _)
    let fU' := frU.comp (fU (D0 hpq) hφ α)
    let fM' := frM.comp (fM (D0 hpq) hφ α)
    have hU' : ∀ g u, fU' (actU (zeta hpq) g u) = actU (zeta hpq) (ρ' g) (fU' u) := fun g u => by
      show frU (fU (D0 hpq) hφ α (actU (zeta hpq) g u)) = _
      rw [hU]
      exact Prod.ext (frob_repM hpq _ _ _) (frob_repM hpq _ _ _)
    have hM' : ∀ g x, fM' (actMM (zeta hpq) g x) = actMM (zeta hpq) (ρ' g) (fM' x) := fun g x => by
      show frM (fM (D0 hpq) hφ α (actMM (zeta hpq) g x)) = _
      rw [hM]
      exact Prod.ext (frob_repM hpq _ _ _) (frob_repM hpq _ _ _)
    let F := linOf fU' (lin_of_equivU hpq _ ha hU')
    let G := linOf fM' (lin_of_equivM hpq _ ha hM')
    have hFi : Function.Injective fU' :=
      ((frobF_injective _).prodMap (frobF_injective _)).comp (fU_bijective _ hφ α).1
    have hGi : Function.Injective fM' :=
      ((frobF_injective _).prodMap (frobF_injective _)).comp (fM_bijective _ hφ α).1
    have hF : IsInter (ζ := zeta hpq) ρ' F := ⟨hFi, hU'⟩
    have hc' : ∀ u u' : UQ p (kF q),
        G (piMap p (kF q) (phi0 p (kF q)) u.1 u'.2 - piMap p (kF q) (phi0 p (kF q)) u'.1 u.2,
          sigmaMap p (kF q) (Phi0 (zeta hpq)) u.2 u'.2) =
        (piMap p (kF q) (frobF q _ (phi0 p (kF q))) (F u).1 (F u').2 -
          piMap p (kF q) (frobF q _ (phi0 p (kF q))) (F u').1 (F u).2,
          sigmaMap p (kF q) (frobF q _ (Phi0 (zeta hpq))) (F u).2 (F u').2) := fun u u' => by
      show frM (fM (D0 hpq) hφ α _) = _
      rw [hc u u']
      refine Prod.ext ?_ ?_
      · show frobF q _ (_ - _) = _
        rw [map_sub, frobF_piMap, frobF_piMap]
        rfl
      · show frobF q _ (sigmaMap p (kF q) (Phi0 (zeta hpq)) (fU (D0 hpq) hφ α u).2
          (fU (D0 hpq) hφ α u').2) = _
        rw [frobF_sigmaMap]
        rfl
    have A := Inter.castT (frobF_phi0 (p := p)) rfl (interOfMaps hζ F G hF hGi hM' hc')
    refine false_of_inter_frob hζ (two_ne_zero_kF hpq) ha (fun y => ?_) A
    rw [frobF_Phi0 hpq, four_fourInv (omg_isPrimitiveRoot hζ) (p_ne_zero_K hζ)]

/-! #### Interface for M6–M8 -/

theorem D0_zeta_prim : IsPrimitiveRoot (D0 hpq).ζ (p ^ gammaP p) := zeta_prim hpq

theorem D0_phi_ne : ∃ x, (D0 hpq).φ x ≠ 0 :=
  ⟨0, by
    show phi0 p (kF q) 0 ≠ 0
    rw [phi0_eq_one (Or.inl rfl)]; exact one_ne_zero⟩

theorem D0_Phi_ne : ∃ ab, (D0 hpq).Φ ab ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : Phi0 (zeta hpq) = 0 := funext h
  have := four_Phi0 (zeta_prim hpq) (1, 0)
  rw [h0, map_zero, Pi.zero_apply, Psi_10] at this
  exact zero_ne_one this

/-- `X ≇ Y` for `Q(D₀)` (Theorem 4.9 with Theorem 5.8). -/
theorem noniso_D0 : IsEmpty (XG p (actQ (D0 hpq)) ≃* YG p (actQ (D0 hpq))) :=
  XY.thm_noniso p (actQ (D0 hpq)) (card_Q (D0 hpq) (card_kF q)) (p_ne_q hpq)
    (actQ_injective (D0 hpq) (D0_zeta_prim hpq)) (admissible_D0 hpq)

end Final

end Adm

end OddIso

end
