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
  endomorphisms (already formalized for Theorem 7.5).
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

end Indecomp

end OddIso

end
