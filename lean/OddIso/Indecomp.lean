module

public import OddIso.Adm.Schur
public import OddIso.Field
public import OddIso.XY

@[expose] public section

/-!
# Proposition 8.2 (`prop:indecomp`): `Q ⋊_τ P` is directly indecomposable

Let `G = Q ⋊_τ P` (`P` acting on `Q = Q(D)` through `τ ∈ Aut(P̄)`), and suppose `G = G₁ × G₂`.
A direct decomposition is recorded as a pair of commuting idempotent endomorphisms
`π₁, π₂` of `G` with `π₁(x) π₂(x) = x` (`Split`, built from `G ≃* H × K` by `Split.ofEquiv`).

* **Step 1** (`Q` lies in one factor). `π_r` maps `Q` into `Q` (elements of order `q`), so the
  images `U'_r ⊆ U = Q/M` of `π_r(Q)` are `P̄`-invariant `k`-subspaces (`ā` acts as `ζ` and
  `k = 𝔽_q[ζ]`) with `U'₁ + U'₂ = U` and `c(U'₁, U'₂) = 0`. Linear algebra
  (`eq_bot_or_eq_bot`): then `U'₁ ∩ U'₂` lies in the radical of `c`, so `U = U'₁ ⊕ U'₂`; the
  projection onto `U'₁` commutes with `P̄`, so it is `diag(l₁, l₂)` on `U = U₁ ⊕ U₂`
  (`diag_of_equivariant`: Schur's lemma `Adm.schur_dU`, `Adm.schur_dV` on the diagonal blocks,
  and `v̄`, which acts on `U₁` trivially and on `U₂` as `ω ≠ 1`, kills the other blocks);
  `c(U₁, U₂) ≠ 0` forces `l₁ = l₂ ∈ {0, 1}`. If `U'₂ = 0`, then `π₂(Q) ≤ Z(Q) = Q'`, so
  `π₂(Q) = π₂(π₂(Q)) = 1`.
  This replaces the paper's appeal to the irreducibility of `U₁`, `U₂` by Schur's lemma for
  endomorphisms (already formalized in `Adm/Schur.lean`).
* **Step 2.** If `π₂(Q) = 1`, then `π₂(P) ≤ P` (a `p`-element commuting with `Q`) and
  `π₂(P) ≤ C_P(Q) = N`; restricting gives a direct factor of `P` inside `N`.
* **Step 3** (`P` has no non-trivial direct factor inside `N`): the hypothesis `NoFactorInN p`,
  proved in `GroupPF.lean` from Prop. 3.2(f).
-/

noncomputable section

namespace OddIso

namespace Indecomp

open Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### Step 1: linear algebra in `U = U₁ ⊕ U₂` -/

section Linear

variable {K : Type} [Field K] (D : QParams p K)

/-- `v̄ = inA (0, 0, 1)` acts on `U₁` trivially and on `U₂` as `ω`. -/
theorem rhoUM_vbar (u : UQ p K) :
    rhoUM D (inA (0, 0, 1)) u = (u.1, omg p D.ζ • u.2) := by
  rw [rhoUM_apply]
  refine Prod.ext (funext fun m => ?_) (funext fun x => ?_)
  · simp [repM_apply, coefM, inA, dU_wt]
  · have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    simp [repM_apply, coefM, inA, dV_wt, ell_apply, ZMod.val_one]

omit [Fact (p ≠ 2)] in
theorem repM_zero {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι) (g : PM p) :
    repM Dm D.ζ g (0 : ι → K) = 0 :=
  funext fun y => by simp [repM_apply]

/-- A `K`-linear endomorphism of `U` that commutes with `P̄` is `diag(l₁, l₂)`. -/
theorem diag_of_equivariant (hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p))
    (E : UQ p K →ₗ[K] UQ p K) (hE : ∀ g u, E (rhoUM D g u) = rhoUM D g (E u)) :
    ∃ l₁ l₂ : K, ∀ u, E u = (l₁ • u.1, l₂ • u.2) := by
  have hω : omg p D.ζ ≠ 1 := (omg_isPrimitiveRoot hζ).ne_one hp.out.one_lt
  obtain ⟨l₁, hl₁⟩ := schur_dU hζ (LinearMap.fst K _ _ ∘ₗ E ∘ₗ LinearMap.inl K _ _)
    fun g f => by
      have h := congrArg Prod.fst (hE g (f, 0))
      simp only [rhoUM_apply, repM_zero] at h
      exact h
  obtain ⟨l₂, hl₂⟩ := schur_dV hζ 1 one_ne_zero 1
    (LinearMap.snd K _ _ ∘ₗ E ∘ₗ LinearMap.inr K _ _) fun g f => by
      have h := congrArg Prod.snd (hE g (0, f))
      simp only [rhoUM_apply, repM_zero] at h
      exact h
  have h21 : ∀ f, (E (f, 0)).2 = 0 := by
    intro f
    have h := congrArg Prod.snd (hE (inA (0, 0, 1)) (f, 0))
    simp only [rhoUM_vbar, smul_zero] at h
    have h' : (1 - omg p D.ζ) • (E (f, 0)).2 = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hω.symm)
  have h12 : ∀ f, (E (0, f)).1 = 0 := by
    intro f
    have h := congrArg Prod.fst (hE (inA (0, 0, 1)) (0, f))
    simp only [rhoUM_vbar] at h
    rw [show ((0 : ZMod p → K), omg p D.ζ • f) = omg p D.ζ • ((0 : ZMod p → K), f) by simp,
      map_smul, Prod.smul_fst] at h
    have h' : (omg p D.ζ - 1) • (E (0, f)).1 = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hω)
  refine ⟨l₁, l₂, fun u => ?_⟩
  have hu : u = (u.1, 0) + (0, u.2) := by simp
  have e1 := LinearMap.congr_fun hl₁ u.1
  have e2 := LinearMap.congr_fun hl₂ u.2
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.id_apply] at e1 e2
  conv_lhs => rw [hu, map_add]
  refine Prod.ext ?_ ?_
  · simp [e1, h12]
  · simp [e2, h21]

/-- **Step 1, linear algebra.** If `U = W₁ + W₂` with `P̄`-invariant `k`-subspaces `W_r` and
`c(W₁, W₂) = 0`, then `W₁ = 0` or `W₂ = 0`. -/
theorem eq_bot_or_eq_bot (hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p)) (hφ : ∃ x, D.φ x ≠ 0)
    (W₁ W₂ : Submodule K (UQ p K)) (h₁ : ∀ g, ∀ u ∈ W₁, rhoUM D g u ∈ W₁)
    (h₂ : ∀ g, ∀ u ∈ W₂, rhoUM D g u ∈ W₂) (hsup : W₁ ⊔ W₂ = ⊤)
    (hc : ∀ u ∈ W₁, ∀ u' ∈ W₂, cQ D u u' = 0) : W₁ = ⊥ ∨ W₂ = ⊥ := by
  have hdec : ∀ u, ∃ a ∈ W₁, ∃ b ∈ W₂, a + b = u := fun u =>
    Submodule.mem_sup.1 (by rw [hsup]; exact Submodule.mem_top)
  have hdis : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    refine cQ_radical D hφ u fun u' => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec u'
    rw [map_add, hc u hu.1 b hb, alt_swap (cQ_self D) a u, hc a ha u hu.2, neg_zero, add_zero]
  have hcompl : IsCompl W₁ W₂ := ⟨disjoint_iff.2 hdis, codisjoint_iff.2 hsup⟩
  set E : UQ p K →ₗ[K] UQ p K := W₁.projection W₂ hcompl with hE_def
  have hE : ∀ a ∈ W₁, ∀ b ∈ W₂, E (a + b) = a := by
    intro a ha b hb
    rw [map_add, Submodule.projection_apply_of_mem_left hcompl ha,
      (Submodule.projection_apply_eq_zero_iff hcompl).2 hb, add_zero]
  have hEq : ∀ g u, E (rhoUM D g u) = rhoUM D g (E u) := by
    intro g u
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec u
    rw [map_add, hE _ (h₁ g a ha) _ (h₂ g b hb), hE a ha b hb]
  obtain ⟨l₁, l₂, hl⟩ := diag_of_equivariant D hζ E hEq
  have hcross : ∀ x y, cQ D (E x) (y - E y) = 0 := fun x y =>
    hc _ (Submodule.projection_apply_mem hcompl x) _ (Submodule.sub_projection_mem hcompl y)
  -- `c(U₁, U₂) ≠ 0`
  obtain ⟨u₁, u₂, hu⟩ : ∃ u₁ u₂, cQ D (u₁, 0) (0, u₂) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : ((Pi.single 0 1 : ZMod p → K), (0 : ZMod p × ZMod p → K)) = 0 := by
      refine cQ_radical D hφ _ fun u' => ?_
      rw [show u' = (u'.1, 0) + (0, u'.2) by simp, map_add, hcon]
      simp [cQ_apply]
    have := congrFun (congrArg Prod.fst h0) 0
    simp at this
  have hu' : cQ D (0, u₂) (u₁, 0) ≠ 0 := by
    rw [alt_swap (cQ_self D)]
    exact neg_ne_zero.2 hu
  have hl1 : (1 - l₂) * l₁ = 0 := by
    have h := hcross (u₁, 0) (0, u₂)
    rw [show E (u₁, 0) = l₁ • ((u₁, 0) : UQ p K) by rw [hl]; simp,
      show ((0, u₂) : UQ p K) - E (0, u₂) = (1 - l₂) • ((0, u₂) : UQ p K) by
        rw [hl]; exact Prod.ext (by simp) (by simp [sub_smul]),
      map_smul, map_smul, LinearMap.smul_apply, smul_smul] at h
    exact (smul_eq_zero.1 h).resolve_right hu
  have hl2 : (1 - l₁) * l₂ = 0 := by
    have h := hcross (0, u₂) (u₁, 0)
    rw [show E (0, u₂) = l₂ • ((0, u₂) : UQ p K) by rw [hl]; simp,
      show ((u₁, 0) : UQ p K) - E (u₁, 0) = (1 - l₁) • ((u₁, 0) : UQ p K) by
        rw [hl]; exact Prod.ext (by simp [sub_smul]) (by simp),
      map_smul, map_smul, LinearMap.smul_apply, smul_smul] at h
    exact (smul_eq_zero.1 h).resolve_right hu'
  have hl12 : l₂ = l₁ := by linear_combination hl2 - hl1
  have hEs : ∀ u, E u = l₁ • u := fun u => by rw [hl, hl12]; rfl
  by_contra hne
  rw [not_or] at hne
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hne.1
  obtain ⟨w', hw', hw0'⟩ := (Submodule.ne_bot_iff _).1 hne.2
  have e1 : E w = w := Submodule.projection_apply_of_mem_left hcompl hw
  have e2 : E w' = 0 := (Submodule.projection_apply_eq_zero_iff hcompl).2 hw'
  rw [hEs] at e1 e2
  have hl0 : l₁ = 0 := (smul_eq_zero.1 e2).resolve_right hw0'
  rw [hl0, zero_smul] at e1
  exact hw0 e1.symm

end Linear

/-! ### Direct decompositions as pairs of endomorphisms -/

/-- A direct decomposition `G = G₁ × G₂`, as commuting idempotent endomorphisms `π₁`, `π₂`
(the projections onto the factors) with `π₁(x) π₂(x) = x`. -/
structure Split (G : Type*) [Group G] where
  /-- the projection onto the first factor -/
  π₁ : G →* G
  /-- the projection onto the second factor -/
  π₂ : G →* G
  mul : ∀ x, π₁ x * π₂ x = x
  comm : ∀ x y, Commute (π₁ x) (π₂ y)
  idem₁ : ∀ x, π₁ (π₁ x) = π₁ x
  idem₂ : ∀ x, π₂ (π₂ x) = π₂ x

namespace Split

variable {G : Type*} [Group G] (s : Split G)

/-- The factors in the other order. -/
def swap : Split G where
  π₁ := s.π₂
  π₂ := s.π₁
  mul x := by rw [← (s.comm x x).eq]; exact s.mul x
  comm x y := (s.comm y x).symm
  idem₁ := s.idem₂
  idem₂ := s.idem₁

theorem swap_π₂ : s.swap.π₂ = s.π₁ := rfl

theorem π₁_π₂ (x : G) : s.π₁ (s.π₂ x) = 1 := by
  have h := s.mul (s.π₂ x)
  rw [s.idem₂] at h
  exact mul_eq_right.1 h

/-- `π₂` commutes with conjugation. -/
theorem π₂_conj (g x : G) : s.π₂ (g * x * g⁻¹) = g * s.π₂ x * g⁻¹ := by
  have h := (s.comm g (g * x * g⁻¹)).eq
  conv_rhs => rw [← s.mul g]
  calc s.π₂ (g * x * g⁻¹) = s.π₁ g * s.π₂ (g * x * g⁻¹) * (s.π₁ g)⁻¹ := by
        rw [h, mul_inv_cancel_right]
    _ = s.π₁ g * s.π₂ g * s.π₂ x * (s.π₁ g * s.π₂ g)⁻¹ := by
        rw [map_mul, map_mul, map_inv, mul_inv_rev]; group

variable {H K : Type*} [Group H] [Group K]

/-- The decomposition given by `G ≃* H × K`. -/
def ofEquiv (e : G ≃* H × K) : Split G where
  π₁ := e.symm.toMonoidHom.comp ((MonoidHom.inl H K).comp ((MonoidHom.fst H K).comp e.toMonoidHom))
  π₂ := e.symm.toMonoidHom.comp ((MonoidHom.inr H K).comp ((MonoidHom.snd H K).comp e.toMonoidHom))
  mul x := by apply e.injective; simp
  comm x y := by
    show _ * _ = _ * _
    apply e.injective
    simp
  idem₁ x := by apply e.injective; simp
  idem₂ x := by apply e.injective; simp

theorem subsingleton_of_π₂ (e : G ≃* H × K) (h : ∀ x, (ofEquiv e).π₂ x = 1) : Subsingleton K := by
  have hk : ∀ k : K, k = 1 := by
    intro k
    have h1 := congrArg (fun x => (e x).2) (h (e.symm (1, k)))
    simpa [ofEquiv] using h1
  exact ⟨fun a b => by rw [hk a, hk b]⟩

theorem subsingleton_of_π₁ (e : G ≃* H × K) (h : ∀ x, (ofEquiv e).π₁ x = 1) : Subsingleton H := by
  have hk : ∀ k : H, k = 1 := by
    intro k
    have h1 := congrArg (fun x => (e x).1) (h (e.symm (k, 1)))
    simpa [ofEquiv] using h1
  exact ⟨fun a b => by rw [hk a, hk b]⟩

end Split

/-! ### Step 3 as a hypothesis -/

variable (p) in
/-- **Step 3 of Prop. 8.2**: `P` has no non-trivial direct factor contained in `N`, phrased with
the projections `ρ₁`, `ρ₂` of `P = B' × B` (proved in `GroupPF.lean`). -/
def NoFactorInN : Prop :=
  ∀ ρ₁ ρ₂ : P p →* P p, (∀ x, ρ₁ x * ρ₂ x = x) → (∀ x y, Commute (ρ₁ x) (ρ₂ y)) →
    (∀ x, ρ₂ (ρ₂ x) = ρ₂ x) → (∀ x, ρ₂ x ∈ N p) → ∀ x, ρ₂ x = 1

/-! ### Steps 1–2: `Q` and `P` inside `Q ⋊_τ P` -/

section Group

open SemidirectProduct Polynomial

variable {q : ℕ} [hq : Fact q.Prime] {D : QParams p (kF p q)} {τ : Pbar p ≃* Pbar p}

variable (D τ) in
/-- `Q ⋊_τ P`. -/
abbrev Gt : Type := XG p ((actQ D).comp τ.toMonoidHom)

/-- `P` is a `p`-group: `x^q = 1` forces `x = 1`. -/
theorem P_eq_one_of_pow (hpq : p ≠ q) {x : P p} (hx : x ^ q = 1) : x = 1 := by
  have h1 : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one hx
  have h2 : orderOf x ∣ p ^ (11 + tauP p + gammaP p) := by
    rw [← card_P (p := p)]; exact orderOf_dvd_natCard x
  have hcop : Nat.Coprime q (p ^ (11 + tauP p + gammaP p)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hq.out hp.out).2 hpq.symm)
  exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hcop) h2)

/-- An element of `Q ⋊_τ P` of order dividing `q` lies in `Q`. -/
theorem right_eq_one_of_pow (hpq : p ≠ q) {g : (Gt D τ)} (hg : g ^ q = 1) : g.right = 1 := by
  have h := congrArg rightHom hg
  rw [map_pow, map_one] at h
  exact P_eq_one_of_pow hpq h

theorem eq_inl_of_right {g : (Gt D τ)} (hg : g.right = 1) : g = inl g.left := by
  conv_lhs => rw [← inl_left_mul_inr_right g, hg, map_one, mul_one]

theorem inl_pow_q (y : Q D) : (inl y : (Gt D τ)) ^ q = 1 := by
  rw [← map_pow, pow_char_Q D y, map_one]

theorem pi_inl_right (hpq : p ≠ q) (π : (Gt D τ) →* (Gt D τ)) (y : Q D) : (π (inl y)).right = 1 :=
  right_eq_one_of_pow hpq (by rw [← map_pow, inl_pow_q, map_one])

/-- `π ∘ inl : Q → Q`. -/
def fQ (hpq : p ≠ q) (π : (Gt D τ) →* (Gt D τ)) : Q D →* Q D where
  toFun y := (π (inl y)).left
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' y y' := by
    rw [map_mul, map_mul, SemidirectProduct.mul_left, pi_inl_right hpq π y, map_one, MulAut.one_apply]

theorem inl_inj {y y' : Q D} (h : (inl y : Gt D τ) = inl y') : y = y' := inl_injective h

theorem pi_inl (hpq : p ≠ q) (π : (Gt D τ) →* (Gt D τ)) (y : Q D) : π (inl y) = inl (fQ hpq π y) :=
  eq_inl_of_right (pi_inl_right hpq π y)

theorem inl_act (x : P p) (y : Q D) : (inl (actQ D (τ (x : Pbar p)) y) : (Gt D τ)) =
    inr x * inl y * (inr x)⁻¹ := by
  refine (inl_aut x y).trans ?_
  rw [map_inv]

theorem fQ_act (hpq : p ≠ q) (π : (Gt D τ) →* (Gt D τ)) (hπ : ∀ g x, π (g * x * g⁻¹) = g * π x * g⁻¹)
    (x : P p) (y : Q D) :
    fQ hpq π (actQ D (τ (x : Pbar p)) y) = actQ D (τ (x : Pbar p)) (fQ hpq π y) := by
  apply inl_inj (τ := τ)
  rw [← pi_inl, inl_act, hπ, pi_inl hpq π, inl_act]

/-- The image of `π(Q)` in `U = Q/M`. -/
def Wadd (hpq : p ≠ q) (π : (Gt D τ) →* (Gt D τ)) : AddSubgroup (UQ p (kF p q)) where
  carrier := {u | ∃ y, (fQ hpq π y).u = u}
  add_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨y * y', by rw [map_mul]; rfl⟩
  zero_mem' := ⟨1, by rw [map_one]; rfl⟩
  neg_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y⁻¹, by rw [map_inv]; rfl⟩

theorem mem_Wadd {hpq : p ≠ q} {π : (Gt D τ) →* (Gt D τ)} {u : UQ p (kF p q)} :
    u ∈ Wadd hpq π ↔ ∃ y, (fQ hpq π y).u = u := Iff.rfl

theorem Wadd_inv (hpq : p ≠ q) (π : (Gt D τ) →* (Gt D τ)) (hπ : ∀ g x, π (g * x * g⁻¹) = g * π x * g⁻¹)
    (g : PM p) (u : UQ p (kF p q)) (hu : u ∈ Wadd hpq π) : rhoUM D g u ∈ Wadd hpq π := by
  obtain ⟨y, rfl⟩ := mem_Wadd.1 hu
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (τ.symm ((eqPM p).symm g))
  have hτ : τ (x : Pbar p) = (eqPM p).symm g := by
    rw [hx, MulEquiv.apply_symm_apply]
  refine mem_Wadd.2 ⟨actQ D (τ (x : Pbar p)) y, ?_⟩
  rw [fQ_act hpq π hπ, actQ_apply, hτ]
  rfl

/-- An additive subgroup of `U` stable under `ζ` is a `k`-subspace (`k = 𝔽_q[ζ]`). -/
theorem smul_mem_of_zeta (hpq : p ≠ q) (hD : D.ζ = zeta p q hpq) (W : AddSubgroup (UQ p (kF p q)))
    (hW : ∀ u ∈ W, D.ζ • u ∈ W) (c : kF p q) {u : UQ p (kF p q)} (hu : u ∈ W) : c • u ∈ W := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  obtain ⟨f, rfl⟩ := exists_aeval_zeta hpq c
  rw [← hD]
  refine Polynomial.induction_on f (fun a => ?_) (fun f g hf hg => ?_) (fun n a ih => ?_)
  · rw [aeval_C, show algebraMap (ZMod q) (kF p q) a = ((a.val : ℕ) : kF p q) by
      rw [← map_natCast (algebraMap (ZMod q) (kF p q)), ZMod.natCast_zmod_val],
      Nat.cast_smul_eq_nsmul]
    exact W.nsmul_mem hu _
  · rw [map_add, add_smul]
    exact W.add_mem hf hg
  · rw [pow_succ (X : (ZMod q)[X]) n, ← mul_assoc, map_mul, aeval_X, mul_comm (aeval D.ζ (Polynomial.C a * X ^ n)) D.ζ,
      mul_smul]
    exact hW _ ih

/-- `π(Q)` as a `k`-subspace of `U`. -/
def Wsub (hpq : p ≠ q) (hD : D.ζ = zeta p q hpq) (π : (Gt D τ) →* (Gt D τ))
    (hπ : ∀ g x, π (g * x * g⁻¹) = g * π x * g⁻¹) : Submodule (kF p q) (UQ p (kF p q)) where
  toAddSubmonoid := (Wadd hpq π).toAddSubmonoid
  smul_mem' c u hu := smul_mem_of_zeta hpq hD (Wadd hpq π)
    (fun u hu => by rw [← rhoUM_aM D u]; exact Wadd_inv hpq π hπ aM u hu) c hu

theorem mem_Wsub {hpq : p ≠ q} {hD : D.ζ = zeta p q hpq} {π : (Gt D τ) →* (Gt D τ)}
    {hπ : ∀ g x, π (g * x * g⁻¹) = g * π x * g⁻¹} {u : UQ p (kF p q)} :
    u ∈ Wsub hpq hD π hπ ↔ ∃ y, (fQ hpq π y).u = u := Iff.rfl

variable (hpq : p ≠ q) (hD : D.ζ = zeta p q hpq) (hφ : ∃ x, D.φ x ≠ 0)
  (hΦ : ∃ ab, D.Φ ab ≠ 0)
include hD hφ hΦ

/-- **Step 1** for one factor: if `π₂(Q) ≤ M`, then `π₂(Q) = 1`; with Steps 2–3, `π₂ = 1`. -/
theorem half (hP3 : NoFactorInN p) (s : Split (Gt D τ)) (h0 : ∀ y, (fQ hpq s.π₂ y).u = 0) :
    ∀ g, s.π₂ g = 1 := by
  have hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p) := hD ▸ zeta_prim hpq
  -- `π₂(Q) = 1`
  have hker : commutator (Q D) ≤ (fQ hpq s.π₂).ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have hz : fQ hpq s.π₂ a ∈ Subgroup.center (Q D) := by
      have : fQ hpq s.π₂ a ∈ ((Subgroup.center (Q D) : Subgroup (Q D)) : Set (Q D)) := by
        rw [center_Q D hφ]; exact h0 a
      exact this
    exact (Subgroup.mem_center_iff.1 hz _).symm
  have hidem : ∀ y, fQ hpq s.π₂ (fQ hpq s.π₂ y) = fQ hpq s.π₂ y := fun y => by
    apply inl_inj (τ := τ)
    rw [← pi_inl, ← pi_inl, s.idem₂]
  have hQ1 : ∀ y, fQ hpq s.π₂ y = 1 := fun y => by
    have hm : fQ hpq s.π₂ y ∈ ((commutator (Q D) : Subgroup (Q D)) : Set (Q D)) := by
      rw [commutator_Q D hφ hΦ]; exact h0 y
    rw [← hidem]
    exact hker hm
  have hQ : ∀ y, s.π₂ (inl y) = 1 := fun y => by rw [pi_inl hpq, hQ1, map_one]
  -- **Step 2**: `π₂(P) ≤ P`
  have hP : ∀ x, s.π₂ (inr x) = inr (s.π₂ (inr x)).right := by
    intro x
    set w := s.π₂ (inr x) with hw
    have hcw : ∀ y, Commute (inl y : (Gt D τ)) w := fun y => by
      have h := s.mul (inl y)
      rw [hQ, mul_one] at h
      rw [← h]
      exact s.comm _ _
    have hwn : w ^ Nat.card (P p) = 1 := by
      have hr : (w ^ Nat.card (P p)).right = 1 := by
        show rightHom (w ^ Nat.card (P p)) = 1
        rw [map_pow]; exact pow_card_eq_one'
      have h1 : s.π₂ (w ^ Nat.card (P p)) = w ^ Nat.card (P p) := by rw [map_pow, hw, s.idem₂]
      rw [← h1, eq_inl_of_right hr, hQ]
    have hc : Commute (inl w.left : (Gt D τ)) (inr w.right) := by
      have h := inl_left_mul_inr_right w
      have : (inr w.right : (Gt D τ)) = (inl w.left)⁻¹ * w := eq_inv_mul_iff_mul_eq.2 h
      rw [this]
      exact (Commute.inv_right (Commute.refl _)).mul_right (hcw _)
    have hln : w.left ^ Nat.card (P p) = 1 := by
      have h := hwn
      rw [← inl_left_mul_inr_right w, hc.mul_pow, ← map_pow, ← map_pow, pow_card_eq_one',
        map_one, mul_one] at h
      exact inl_injective (h.trans (map_one _).symm)
    have hl : w.left = 1 := by
      have hg := pow_gcd_eq_one.2 ⟨hln, pow_char_Q D w.left⟩
      have hcop : Nat.gcd (Nat.card (P p)) q = 1 := by
        rw [card_P (p := p)]
        exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hp.out hq.out).2 hpq)
      rwa [hcop, pow_one] at hg
    conv_lhs => rw [← inl_left_mul_inr_right w, hl, map_one, one_mul]
  -- the projections of `P`
  let ρ₁ : P p →* P p := rightHom.comp (s.π₁.comp inr)
  let ρ₂ : P p →* P p := rightHom.comp (s.π₂.comp inr)
  have hρ₂ : ∀ x, s.π₂ (inr x) = inr (ρ₂ x) := hP
  have hρ := hP3 ρ₁ ρ₂
    (fun x => by
      show rightHom (s.π₁ (inr x)) * rightHom (s.π₂ (inr x)) = x
      rw [← map_mul, s.mul, rightHom_inr])
    (fun x y => (s.comm (inr x) (inr y)).map rightHom)
    (fun x => by
      show rightHom (s.π₂ (inr (ρ₂ x))) = ρ₂ x
      rw [← hρ₂, s.idem₂]; rfl)
    (fun x => by
      -- `π₂(x)` centralizes `Q`, so it acts trivially: `x ∈ C_P(Q) = N`
      have hcen : ∀ y : Q D, actQ D (τ (ρ₂ x : Pbar p)) y = y := by
        intro y
        apply inl_inj (τ := τ)
        rw [inl_act, ← hρ₂]
        have h := s.mul (inl y)
        rw [hQ, mul_one] at h
        rw [← h, ← (s.comm (inl y) (inr x)).eq, mul_inv_cancel_right]
      have h1 : τ (ρ₂ x : Pbar p) = 1 :=
        actQ_injective D hζ (by rw [map_one]; exact MulEquiv.ext hcen)
      rw [map_eq_one_iff _ τ.injective, QuotientGroup.eq_one_iff] at h1
      exact h1)
  intro g
  rw [← inl_left_mul_inr_right g, map_mul, hQ, hρ₂, hρ, map_one, one_mul]

/-- **Prop. 8.2** for a decomposition given by endomorphisms. -/
theorem eq_one_or_eq_one (hP3 : NoFactorInN p) (s : Split (Gt D τ)) :
    (∀ g, s.π₁ g = 1) ∨ (∀ g, s.π₂ g = 1) := by
  have hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p) := hD ▸ zeta_prim hpq
  have hc₁ : ∀ g x, s.π₁ (g * x * g⁻¹) = g * s.π₁ x * g⁻¹ := s.swap.π₂_conj
  have hc₂ : ∀ g x, s.π₂ (g * x * g⁻¹) = g * s.π₂ x * g⁻¹ := s.π₂_conj
  let W₁ := Wsub hpq hD s.π₁ hc₁
  let W₂ := Wsub hpq hD s.π₂ hc₂
  have hsplit : ∀ y : Q D, fQ hpq s.π₁ y * fQ hpq s.π₂ y = y := fun y => by
    apply inl_inj (τ := τ)
    rw [map_mul, ← pi_inl, ← pi_inl, s.mul]
  have hsup : W₁ ⊔ W₂ = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have h : (fQ hpq s.π₁ ⟨u, 0⟩).u + (fQ hpq s.π₂ ⟨u, 0⟩).u = u :=
      congrArg Heis.u (hsplit (⟨u, 0⟩ : Q D))
    rw [← h]
    exact Submodule.add_mem_sup (mem_Wsub.2 ⟨_, rfl⟩) (mem_Wsub.2 ⟨_, rfl⟩)
  have hc : ∀ u ∈ W₁, ∀ u' ∈ W₂, cQ D u u' = 0 := by
    intro u hu u' hu'
    obtain ⟨y, rfl⟩ := mem_Wsub.1 hu
    obtain ⟨y', rfl⟩ := mem_Wsub.1 hu'
    have hcomm : fQ hpq s.π₁ y * fQ hpq s.π₂ y' = fQ hpq s.π₂ y' * fQ hpq s.π₁ y := by
      apply inl_inj (τ := τ)
      rw [map_mul, map_mul, ← pi_inl, ← pi_inl]
      exact (s.comm _ _).eq
    have h := Heis.commutator_eq D.h2 (fQ hpq s.π₁ y) (fQ hpq s.π₂ y')
    rw [hcomm, mul_inv_cancel_right, mul_inv_cancel] at h
    exact (congrArg Heis.x h).symm
  rcases eq_bot_or_eq_bot D hζ hφ W₁ W₂ (fun g u hu => Wadd_inv hpq s.π₁ hc₁ g u hu)
    (fun g u hu => Wadd_inv hpq s.π₂ hc₂ g u hu) hsup hc with h | h
  · left
    refine half hpq hD hφ hΦ hP3 s.swap fun y => ?_
    have : (fQ hpq s.π₁ y).u ∈ W₁ := mem_Wsub.2 ⟨y, rfl⟩
    rwa [h, Submodule.mem_bot] at this
  · right
    refine half hpq hD hφ hΦ hP3 s fun y => ?_
    have : (fQ hpq s.π₂ y).u ∈ W₂ := mem_Wsub.2 ⟨y, rfl⟩
    rwa [h, Submodule.mem_bot] at this

/-- **Proposition 8.2**: `Q ⋊_τ P` is directly indecomposable. -/
theorem indecomposable (hP3 : NoFactorInN p) {H K : Type*} [Group H] [Group K]
    (e : (Gt D τ) ≃* H × K) : Subsingleton H ∨ Subsingleton K :=
  (eq_one_or_eq_one hpq hD hφ hΦ hP3 (Split.ofEquiv e)).imp (Split.subsingleton_of_π₁ e)
    (Split.subsingleton_of_π₂ e)

end Group

end Indecomp

end OddIso

end
