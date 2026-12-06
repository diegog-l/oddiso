module

public import OddIso.Adm.Explicit
public import OddIso.Adm.Steps

@[expose] public section

/-!
# Theorem 7.7 (`thm:explicit`): `(P̄, Q(ζ, φ_η, Φ₀))` is admissible

The parameters (`Deta`) over `k = 𝔽_{q^f}`: `ζ` of order `p^γ`, `φ_η = δ₀ + δ₁ + η δ₂`
(`δ₀ + η δ₁` if `p = 3`) with `η` a generator of `kˣ`, and `Φ₀ = fourInv Ψ`.

Given `ρ ∈ Aut(PM)` and `α ∈ Aut(Q)` with `α(g·x) = ρ(g)·α(x)`, Steps 2 and 3 of Lemma 6.7
(`step3`, `fM_zeta_sq`) give `ρ(ā) = ā^{q^m}` with `m < f`, and `f_U`, `f_M` are
`Fr^m`-semilinear. Compose them with the
coordinatewise `σ = Fr^j`, `j = f - m` (`mapF`), and `ρ` with `ρ_{q^j} : (n, a, e) ↦
(q^j n, q^j a, e)` (`qAut`): this gives `k`-linear intertwining data (`interOfMaps`) for
`ρ' = ρ_{q^j} ∘ ρ`, which fixes `ā`, carrying `(φ_η, Φ₀)` to `(φ_{σ(η)}, σΦ₀)`.

* `m = 0`: `σ = Fr^f` is the identity and `ρ' = ρ`, so `ρ` is inner (`inner_of_inter`).
* `m ≠ 0`: `(η^{q^j}/η)^p = 1` (`pow_p_of_inter`), so `q^f - 1 ∣ p (q^j - 1)` with `0 < j < f`,
  which is impossible as `p² ∣ q^f - 1` (`not_dvd_p_mul`).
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

/-! ### `ρ_N : (n, a, e) ↦ (N n, N a, e)` -/

section RhoQ

theorem eAct_smul (c : ZMod p) (e : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) :
    eAct p e (c • a) = c • eAct p e a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [eAct, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- `(n, a, e) ↦ (N n, N a, e)`. -/
def qFun (N : ℕ) (x : PM p) : PM p := ⟨(N : ZMod (p ^ gammaP p)) * x.n, (N : ZMod p) • x.a, x.e⟩

theorem qFun_mul (N : ℕ) (x y : PM p) : qFun N (x * y) = qFun N x * qFun N y := by
  refine PM.ext (mul_add _ _ _) ?_ rfl
  show (N : ZMod p) • (x.a + eAct p x.e y.a) = (N : ZMod p) • x.a + eAct p x.e ((N : ZMod p) • y.a)
  rw [smul_add, eAct_smul]

theorem qFun_qFun (N N' : ℕ) (x : PM p) : qFun N (qFun N' x) = qFun (N * N') x := by
  refine PM.ext ?_ ?_ rfl
  · show (N : ZMod (p ^ gammaP p)) * ((N' : ZMod (p ^ gammaP p)) * x.n) =
      ((N * N' : ℕ) : ZMod (p ^ gammaP p)) * x.n
    rw [Nat.cast_mul, mul_assoc]
  · show (N : ZMod p) • ((N' : ZMod p) • x.a) = ((N * N' : ℕ) : ZMod p) • x.a
    rw [smul_smul, Nat.cast_mul]

theorem qFun_eq_self {N : ℕ} (hN : (N : ZMod (p ^ gammaP p)) = 1) (x : PM p) : qFun N x = x := by
  have hγ : gammaP p ≠ 0 := (gammaP_pos p).ne'
  have hN' : (N : ZMod p) = 1 := by
    have := congrArg (ZMod.castHom (dvd_pow_self p hγ) (ZMod p)) hN
    rwa [map_natCast, map_one] at this
  refine PM.ext ?_ ?_ rfl
  · show (N : ZMod (p ^ gammaP p)) * x.n = x.n
    rw [hN, one_mul]
  · show (N : ZMod p) • x.a = x.a
    rw [hN', one_smul]

/-- `ρ_N` as an automorphism of `PM`, for `N N' ≡ 1 (mod p^γ)`. -/
def qAut (N N' : ℕ) (h : ((N * N' : ℕ) : ZMod (p ^ gammaP p)) = 1) : PM p ≃* PM p :=
  mkAut (qFun N) (qFun N') (qFun_mul N)
    (fun x => by rw [qFun_qFun, qFun_eq_self (by rwa [mul_comm])])
    (fun x => by rw [qFun_qFun, qFun_eq_self h])

theorem qAut_apply (N N' : ℕ) (h : ((N * N' : ℕ) : ZMod (p ^ gammaP p)) = 1) (x : PM p) :
    qAut N N' h x = qFun N x := rfl

omit hp [GammaP p] [Fact (p ≠ 2)] in
theorem pow_val_natCast_mul {M : Type*} [Monoid M] {n : ℕ} [NeZero n] {ξ : M} (hξ : ξ ^ n = 1)
    (N : ℕ) (a : ZMod n) : ξ ^ ((N : ZMod n) * a).val = (ξ ^ a.val) ^ N := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ← pow_eq_pow_mod _ hξ, ← pow_mul,
    mul_comm]

/-- `x ↦ x^N` carries the coefficients of `g` to those of `ρ_N(g)`. -/
theorem coefM_qFun {K : Type} [Field K] {ζ : K} (hζ : ζ ^ p ^ gammaP p = 1) {ι : Type}
    [AddCommGroup ι] (Dm : MonoData p ι) (N : ℕ) (g : PM p) (y : ι) :
    coefM Dm ζ g y ^ N = coefM Dm ζ (qFun N g) y := by
  have : NeZero (p ^ gammaP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hξ : (ζ ^ Dm.n) ^ p ^ gammaP p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hw : Dm.wt y ((N : ZMod p) • g.a) = (N : ZMod p) * Dm.wt y g.a := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]
  rw [coefM, coefM, mul_pow]
  show _ = ζ ^ (Dm.n * ((N : ZMod (p ^ gammaP p)) * g.n).val) *
    omg p ζ ^ (Dm.wt y ((N : ZMod p) • g.a)).val
  rw [hw]
  simp only [pow_mul]
  rw [pow_val_natCast_mul hξ, pow_val_natCast_mul (omg_pow_p p hζ)]

end RhoQ

/-! ### Ring endomorphisms applied coordinatewise -/

section MapF

variable {K : Type} [Field K] (σ : K →+* K)

/-- `σ` applied coordinatewise. -/
def mapF (ι : Type) : (ι → K) →+ (ι → K) := σ.toAddMonoidHom.compLeft ι

theorem mapF_apply {ι : Type} (f : ι → K) (y : ι) : mapF σ ι f y = σ (f y) := rfl

theorem mapF_injective (ι : Type) : Function.Injective (mapF σ ι) := fun f f' h =>
  funext fun y => σ.injective (congrFun h y)

theorem mapF_smul {ι : Type} (c : K) (f : ι → K) : mapF σ ι (c • f) = σ c • mapF σ ι f := by
  funext y
  simp only [mapF_apply, Pi.smul_apply, smul_eq_mul, map_mul]

omit [Fact (p ≠ 2)] in
theorem mapF_piMap (φ : ZMod p → K) (f₁ : ZMod p → K) (f₂ : ZMod p × ZMod p → K) :
    mapF σ _ (piMap p K φ f₁ f₂) = piMap p K (mapF σ _ φ) (mapF σ _ f₁) (mapF σ _ f₂) := by
  funext y
  simp only [mapF_apply, piMap_apply, map_sum, map_mul]

omit [Fact (p ≠ 2)] in
theorem mapF_sigmaMap (Φ f f' : ZMod p × ZMod p → K) :
    mapF σ _ (sigmaMap p K Φ f f') = sigmaMap p K (mapF σ _ Φ) (mapF σ _ f) (mapF σ _ f') := by
  funext y
  simp only [mapF_apply, sigmaMap_apply, map_sum, map_mul]

omit [Fact (p ≠ 2)] in
theorem mapF_phiEta (η : K) : mapF σ _ (phiEta p K η) = phiEta p K (σ η) := by
  funext x
  simp only [mapF_apply, phiEta]
  split_ifs <;> simp

/-- If `σ x = x^N`, then `σ` intertwines `g` with `ρ_N(g)`. -/
theorem mapF_repM {N : ℕ} (hσ : ∀ x, σ x = x ^ N) {ζ : K} (hζ : ζ ^ p ^ gammaP p = 1) {ι : Type}
    [AddCommGroup ι] (Dm : MonoData p ι) (g : PM p) (f : ι → K) :
    mapF σ ι (repM Dm ζ g f) = repM Dm ζ (qFun N g) (mapF σ ι f) := by
  funext y
  rw [mapF_apply, repM_apply, repM_apply, map_mul, hσ, coefM_qFun hζ]
  rfl

end MapF

/-- An additive map that is `K`-linear, as a linear map. -/
def linOf {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →+ W) (h : ∀ (l : K) v, f (l • v) = l • f v) : V →ₗ[K] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := h

/-! ### Theorem 7.7 over `k = 𝔽_{q^f}` -/

section Final

variable {q : ℕ} [hq : Fact q.Prime]

/-- The parameters of Theorem 7.7: `ζ`, `φ_η = δ₀ + δ₁ + η δ₂` (`δ₀ + η δ₁` if `p = 3`) with `η`
a generator of `kˣ`, and `Φ₀`, over `k = 𝔽_{q^f}`. -/
def Deta (hpq : p ≠ q) (hq2 : q ≠ 2) : QParams p (kF p q) where
  ζ := zeta p q hpq
  hζ := (zeta_prim hpq).pow_eq_one
  φ := phiEta p (kF p q) (eta p q hpq)
  Φ := Phi0 (zeta p q hpq)
  hΦ := Phi0_neg
  h2 := two_ne_zero_kF _ hq2

omit [Fact (p ≠ 2)] in
theorem pow_q_pow_fOrd (hpq : p ≠ q) (x : kF p q) : x ^ q ^ fOrd p q = x := by
  letI := Fintype.ofFinite (kF p q)
  have := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, card_kF hpq] at this

theorem Deta_phi_ne (hpq : p ≠ q) (hq2 : q ≠ 2) : ∃ x, (Deta hpq hq2).φ x ≠ 0 :=
  ⟨0, by
    show phiEta p (kF p q) (eta p q hpq) 0 ≠ 0
    rw [phiEta_zero]; exact one_ne_zero⟩

/-- Theorem 7.7 (`thm:explicit`): `(P̄, Q(ζ, φ_η, Φ₀))` is admissible. -/
theorem admissible_Deta (hpq : p ≠ q) (hq2 : q ≠ 2) : Admissible p (actQ (Deta hpq hq2)) := by
  have hζ := zeta_prim hpq
  have hζ1 : zeta p q hpq ^ p ^ gammaP p = 1 := hζ.pow_eq_one
  have hη := eta_ne_zero hpq
  have hp2 : p ≠ 2 := Fact.out
  have hφ := Deta_phi_ne hpq hq2
  refine admissible_of_PM (Deta hpq hq2) (card_Q _ (card_kF hpq)) hpq fun ρ α hα => ?_
  obtain ⟨m, hmf, hρa, hfU⟩ := step3 (hpq := hpq) (Deta hpq hq2) rfl hφ ρ α hα
  have hfM := fM_zeta_sq (hpq := hpq) (Deta hpq hq2) rfl hφ ρ α hα hρa
  set f := fOrd p q with hfdef
  set j := f - m with hjdef
  have hqf : ((q ^ j * q ^ m : ℕ) : ZMod (p ^ gammaP p)) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hmf.le, Nat.cast_pow]
    exact pow_orderOf_eq_one _
  let σ : kF p q →+* kF p q := iterateFrobenius (kF p q) q j
  have hσ : ∀ x, σ x = x ^ q ^ j := fun x => iterateFrobenius_def _ _ x
  have hσx : ∀ x : kF p q, σ (x ^ q ^ m) = x := fun x => by
    rw [hσ, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hmf.le, pow_q_pow_fOrd hpq]
  let ρ' := ρ.trans (qAut (q ^ j) (q ^ m) hqf)
  have ha : ρ' aM = aM := by
    show qFun (q ^ j) (ρ aM) = aM
    rw [hρa]
    refine PM.ext ?_ ?_ rfl
    · show ((q ^ j : ℕ) : ZMod (p ^ gammaP p)) * ((q ^ m : ℕ) : ZMod (p ^ gammaP p)) = 1
      rw [← Nat.cast_mul]; exact hqf
    · show ((q ^ j : ℕ) : ZMod p) • (0 : ZMod p × ZMod p × ZMod p) = 0
      exact smul_zero _
  -- `f_U`, `f_M` composed with `Fr^j`
  let frU : UQ p (kF p q) →+ UQ p (kF p q) := (mapF σ _).prodMap (mapF σ _)
  let frM : MQ p (kF p q) →+ MQ p (kF p q) := (mapF σ _).prodMap (mapF σ _)
  let fU' := frU.comp (fU (Deta hpq hq2) hφ α)
  let fM' := frM.comp (fM (Deta hpq hq2) hφ α)
  have hUsl := semilin_of_zeta hpq (fU (Deta hpq hq2) hφ α) m hfU
  have hMsl := semilin_of_zeta_sq hp2 hpq (fM (Deta hpq hq2) hφ α) m hfM
  have hUlin : ∀ (x : kF p q) u, fU' (x • u) = x • fU' u := fun x u => by
    show frU (fU (Deta hpq hq2) hφ α (x • u)) = x • frU (fU (Deta hpq hq2) hφ α u)
    rw [hUsl]
    exact Prod.ext ((mapF_smul σ _ _).trans (by rw [hσx]; rfl))
      ((mapF_smul σ _ _).trans (by rw [hσx]; rfl))
  have hMlin : ∀ (x : kF p q) v, fM' (x • v) = x • fM' v := fun x v => by
    show frM (fM (Deta hpq hq2) hφ α (x • v)) = x • frM (fM (Deta hpq hq2) hφ α v)
    rw [hMsl]
    exact Prod.ext ((mapF_smul σ _ _).trans (by rw [hσx]; rfl))
      ((mapF_smul σ _ _).trans (by rw [hσx]; rfl))
  have hU : ∀ g u, fU (Deta hpq hq2) hφ α (actU (zeta p q hpq) g u) =
      actU (zeta p q hpq) (ρ g) (fU (Deta hpq hq2) hφ α u) := fun g u => by
    have := fU_equivariant (Deta hpq hq2) hφ ρ α hα g u
    rwa [rhoUM_apply, rhoUM_apply] at this
  have hM : ∀ g x, fM (Deta hpq hq2) hφ α (actMM (zeta p q hpq) g x) =
      actMM (zeta p q hpq) (ρ g) (fM (Deta hpq hq2) hφ α x) := fun g x => by
    have := fM_equivariant (Deta hpq hq2) hφ ρ α hα g x
    rwa [rhoMM_apply, rhoMM_apply] at this
  have hU' : ∀ g u, fU' (actU (zeta p q hpq) g u) = actU (zeta p q hpq) (ρ' g) (fU' u) :=
    fun g u => by
      show frU (fU (Deta hpq hq2) hφ α (actU (zeta p q hpq) g u)) = _
      rw [hU]
      exact Prod.ext (mapF_repM σ hσ hζ1 _ _ _) (mapF_repM σ hσ hζ1 _ _ _)
  have hM' : ∀ g x, fM' (actMM (zeta p q hpq) g x) = actMM (zeta p q hpq) (ρ' g) (fM' x) :=
    fun g x => by
      show frM (fM (Deta hpq hq2) hφ α (actMM (zeta p q hpq) g x)) = _
      rw [hM]
      exact Prod.ext (mapF_repM σ hσ hζ1 _ _ _) (mapF_repM σ hσ hζ1 _ _ _)
  let F := linOf fU' hUlin
  let G := linOf fM' hMlin
  have hFi : Function.Injective fU' :=
    ((mapF_injective σ _).prodMap (mapF_injective σ _)).comp
      (fU_bijective (Deta hpq hq2) hφ α).1
  have hGi : Function.Injective fM' :=
    ((mapF_injective σ _).prodMap (mapF_injective σ _)).comp
      (fM_bijective (Deta hpq hq2) hφ α).1
  have hF : IsInter (ζ := zeta p q hpq) ρ' F := ⟨hFi, hU'⟩
  have hc : ∀ u u' : UQ p (kF p q),
      fM (Deta hpq hq2) hφ α (piMap p (kF p q) (phiEta p (kF p q) (eta p q hpq)) u.1 u'.2 -
        piMap p (kF p q) (phiEta p (kF p q) (eta p q hpq)) u'.1 u.2,
        sigmaMap p (kF p q) (Phi0 (zeta p q hpq)) u.2 u'.2) =
      (piMap p (kF p q) (phiEta p (kF p q) (eta p q hpq)) (fU (Deta hpq hq2) hφ α u).1
          (fU (Deta hpq hq2) hφ α u').2 -
        piMap p (kF p q) (phiEta p (kF p q) (eta p q hpq)) (fU (Deta hpq hq2) hφ α u').1
          (fU (Deta hpq hq2) hφ α u).2,
        sigmaMap p (kF p q) (Phi0 (zeta p q hpq)) (fU (Deta hpq hq2) hφ α u).2
          (fU (Deta hpq hq2) hφ α u').2) :=
    fun u u' => fM_c (Deta hpq hq2) hφ α u u'
  have hc' : ∀ u u' : UQ p (kF p q),
      G (piMap p (kF p q) (phiEta p (kF p q) (eta p q hpq)) u.1 u'.2 -
          piMap p (kF p q) (phiEta p (kF p q) (eta p q hpq)) u'.1 u.2,
        sigmaMap p (kF p q) (Phi0 (zeta p q hpq)) u.2 u'.2) =
      (piMap p (kF p q) (mapF σ _ (phiEta p (kF p q) (eta p q hpq))) (F u).1 (F u').2 -
          piMap p (kF p q) (mapF σ _ (phiEta p (kF p q) (eta p q hpq))) (F u').1 (F u).2,
        sigmaMap p (kF p q) (mapF σ _ (Phi0 (zeta p q hpq))) (F u).2 (F u').2) :=
    fun u u' => by
      show frM (fM (Deta hpq hq2) hφ α _) = _
      rw [hc u u']
      refine Prod.ext ?_ ?_
      · show mapF σ _ (_ - _) = _
        rw [map_sub, mapF_piMap, mapF_piMap]
        rfl
      · show mapF σ _ (sigmaMap p (kF p q) (Phi0 (zeta p q hpq)) (fU (Deta hpq hq2) hφ α u).2
          (fU (Deta hpq hq2) hφ α u').2) = _
        rw [mapF_sigmaMap]
        rfl
  have A := Inter.castT (mapF_phiEta σ (eta p q hpq)) rfl (interOfMaps hζ F G hF hGi hM' hc')
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · -- `m = 0`: `σ = Fr^f` is the identity and `ρ' = ρ`
    have hσid : ∀ x, σ x = x := fun x => by
      rw [hσ, hjdef, hm0, Nat.sub_zero, pow_q_pow_fOrd hpq]
    have hmapid : ∀ (ι : Type) (g : ι → kF p q), mapF σ ι g = g := fun ι g =>
      funext fun y => hσid (g y)
    have A' := Inter.castT (by rw [hσid]) (hmapid _ _) A
    obtain ⟨g, hg⟩ := inner_of_inter hζ ha (phiEta_ne_zero_iff hη) A'
    refine ⟨g, ?_⟩
    rw [← hg]
    have hqj : ((q ^ j : ℕ) : ZMod (p ^ gammaP p)) = 1 := by
      rw [hm0, pow_zero, mul_one] at hqf; exact hqf
    refine MulEquiv.ext fun x => ?_
    show ρ x = qFun (q ^ j) (ρ x)
    rw [qFun_eq_self hqj]
  · -- `m ≠ 0`: `(η^{q^j}/η)^p = 1` contradicts the order of `η`
    exfalso
    have hση : σ (eta p q hpq) ≠ 0 := by rw [hσ]; exact pow_ne_zero _ hη
    have hpow := pow_p_of_inter hζ ha hη hση A
    have hqj1 : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.out.pos
    have e : σ (eta p q hpq) / eta p q hpq = eta p q hpq ^ (q ^ j - 1) := by
      rw [hσ, pow_sub₀ _ hη hqj1, pow_one, div_eq_mul_inv]
    rw [e, ← pow_mul] at hpow
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [orderOf_eta hpq, mul_comm] at hdvd
    have hp2' : p ^ 2 ∣ q ^ f - 1 :=
      (pow_dvd_pow p (two_le_gammaP p)).trans (pow_gammaP_dvd hpq)
    exact not_dvd_p_mul hq.out.two_le hp2' (by omega) (by omega) hdvd

/-! #### Interface for the later sections -/

theorem Deta_zeta_prim (hpq : p ≠ q) (hq2 : q ≠ 2) :
    IsPrimitiveRoot (Deta hpq hq2).ζ (p ^ gammaP p) := zeta_prim hpq

theorem Deta_Phi_ne (hpq : p ≠ q) (hq2 : q ≠ 2) : ∃ ab, (Deta hpq hq2).Φ ab ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : Phi0 (zeta p q hpq) = 0 := funext h
  have := four_Phi0 (zeta_prim hpq) (1, 0)
  rw [h0, map_zero, Pi.zero_apply, Psi_10] at this
  exact zero_ne_one this

theorem card_Q_Deta (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Nat.card (Q (Deta hpq hq2)) = q ^ (fOrd p q * (p + 3 * p ^ 2)) :=
  card_Q _ (card_kF hpq)

/-- `X ≇ Y` for `Q(ζ, φ_η, Φ₀)` (Corollary 5.3 with Theorem 7.7). -/
theorem noniso_Deta (hpq : p ≠ q) (hq2 : q ≠ 2) :
    IsEmpty (XG p (actQ (Deta hpq hq2)) ≃* YG p (actQ (Deta hpq hq2))) :=
  XY.thm_noniso p (actQ (Deta hpq hq2)) (card_Q_Deta hpq hq2) hpq
    (actQ_injective (Deta hpq hq2) (Deta_zeta_prim hpq hq2)) (admissible_Deta hpq hq2)

end Final

end Adm

end OddIso

end
