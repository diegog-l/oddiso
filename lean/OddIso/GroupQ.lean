module

public import OddIso.Models

@[expose] public section

/-!
# Subsection 6.3: the `q`-group `Q` (Construction 6.4, Lemma 6.5(a))

* `Heis c`: the generic class-two group `U × M` with `(u,x)(u',x') = (u+u', x+x'+½c(u,u'))`
  for an alternating bilinear `c`.
* `QParams`: the data `ζ`, `φ`, `Φ` (with `Φ` odd) over a field `K`.
* `cQ`: the commutator map. We take `M = T₁ ⊕ T₂` directly, and
  `c((u₁,u₂),(u₁',u₂')) = (π_φ(u₁,u₂') - π_φ(u₁',u₂), σ_Φ(u₂,u₂'))`.
  This is the paper's `c(u,u') = u ∧ u' + 𝓡`, read through the isomorphism
  `∧²U/𝓡 ≅ T₁ ⊕ T₂` induced by `(π₁, π₂)`: `𝓡 = ∧²U₁ ⊕ ker π₁ ⊕ ker π₂`, and `π₁`, `π₂` are
  onto.
* `actQ`: the action of `P̄` on `Q`, `(u, x)^g = (ug, xg)`.
* Lemma 6.5(a): `|Q| = q^(2p + 6p²)`, `x^q = 1`, `Z(Q) = Q' = M` (if `φ ≠ 0`, `Φ ≠ 0`; for
  `φ = 0` or `Φ = 0`, `Q D` is not the paper's `Q`).
-/

noncomputable section

namespace OddIso

/-! ### Generic class-two group from an alternating bilinear map -/

section Heis

variable {K U M : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]

/-- `U × M` with product `(u,x)(u',x') = (u+u', x+x'+½c(u,u'))`. -/
@[ext] structure Heis (c : U →ₗ[K] U →ₗ[K] M) where
  u : U
  x : M

variable {c : U →ₗ[K] U →ₗ[K] M}

/-- The group structure on `Heis c`. The inverse law needs `c` to be alternating
(`c u u = 0`), which is required as a `Fact`. -/
instance [hc : Fact (∀ u, c u u = 0)] : Group (Heis c) where
  mul p q := ⟨p.u + q.u, p.x + q.x + (2 : K)⁻¹ • c p.u q.u⟩
  one := ⟨0, 0⟩
  inv p := ⟨-p.u, -p.x⟩
  mul_assoc p q r := by
    refine Heis.ext ?_ ?_
    · exact add_assoc _ _ _
    · show p.x + q.x + (2 : K)⁻¹ • c p.u q.u + r.x + (2 : K)⁻¹ • c (p.u + q.u) r.u =
        p.x + (q.x + r.x + (2 : K)⁻¹ • c q.u r.u) + (2 : K)⁻¹ • c p.u (q.u + r.u)
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel
  one_mul p := by
    refine Heis.ext ?_ ?_
    · exact zero_add _
    · show 0 + p.x + (2 : K)⁻¹ • c 0 p.u = p.x
      simp
  mul_one p := by
    refine Heis.ext ?_ ?_
    · exact add_zero _
    · show p.x + 0 + (2 : K)⁻¹ • c p.u 0 = p.x
      simp
  inv_mul_cancel p := by
    refine Heis.ext ?_ ?_
    · exact neg_add_cancel _
    · show -p.x + p.x + (2 : K)⁻¹ • c (-p.u) p.u = 0
      simp [hc.out]

/-- `c` alternating implies `c` antisymmetric. -/
theorem alt_swap {c : U →ₗ[K] U →ₗ[K] M} (hc : ∀ u, c u u = 0) (u u' : U) :
    c u' u = - c u u' := by
  have h := hc (u + u')
  simp only [map_add, LinearMap.add_apply, hc, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable [Fact (∀ u, c u u = 0)]

namespace Heis

@[simp] theorem mul_u (p q : Heis c) : (p * q).u = p.u + q.u := rfl
@[simp] theorem mul_x (p q : Heis c) :
    (p * q).x = p.x + q.x + (2 : K)⁻¹ • c p.u q.u := rfl
@[simp] theorem one_u : (1 : Heis c).u = 0 := rfl
@[simp] theorem one_x : (1 : Heis c).x = 0 := rfl
@[simp] theorem inv_u (p : Heis c) : (p⁻¹).u = -p.u := rfl
@[simp] theorem inv_x (p : Heis c) : (p⁻¹).x = -p.x := rfl

/-- `(u,x)^n = (n u, n x)`. -/
theorem pow_eq (p : Heis c) (n : ℕ) : p ^ n = ⟨n • p.u, n • p.x⟩ := by
  induction n with
  | zero => rw [pow_zero]; refine Heis.ext ?_ ?_ <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    refine Heis.ext ?_ ?_
    · simp [succ_nsmul]
    · simp only [mul_x, succ_nsmul]
      have hcu : c p.u p.u = 0 := (Fact.out : ∀ u, c u u = 0) p.u
      simp [hcu]

/-- The commutator `p q p⁻¹ q⁻¹` is `(0, c(p.u, q.u))` (needs `2 ≠ 0` in `K`). -/
theorem commutator_eq (h2 : (2 : K) ≠ 0) (p q : Heis c) :
    p * q * p⁻¹ * q⁻¹ = ⟨0, c p.u q.u⟩ := by
  have hc : ∀ u, c u u = 0 := Fact.out
  refine Heis.ext ?_ ?_
  · show p.u + q.u + -p.u + -q.u = 0
    abel
  · calc (p * q * p⁻¹ * q⁻¹).x = ((2 : K)⁻¹ + (2 : K)⁻¹) • c p.u q.u := by
          simp only [mul_x, mul_u, inv_x, inv_u, map_add, map_neg, LinearMap.add_apply,
            LinearMap.neg_apply, hc, alt_swap hc q.u p.u, add_zero, zero_add]
          module
      _ = c p.u q.u := by rw [← two_mul, mul_inv_cancel₀ h2, one_smul]

/-- If the radical of `c` is `0`, then `Z(Heis c) = {(0, x)}`. -/
theorem center_eq (h2 : (2 : K) ≠ 0) (hrad : ∀ u, (∀ u', c u u' = 0) → u = 0) :
    (Subgroup.center (Heis c) : Set (Heis c)) = {p | p.u = 0} := by
  ext p
  simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_ofPred_eq]
  constructor
  · intro hp
    apply hrad
    intro u'
    have hq := hp ⟨u', 0⟩
    have h1 : p * (⟨u', 0⟩ : Heis c) * p⁻¹ * (⟨u', 0⟩ : Heis c)⁻¹ = 1 := by
      rw [← hq]; group
    rw [commutator_eq h2] at h1
    simpa using congrArg Heis.x h1
  · intro hp g
    refine Heis.ext ?_ ?_
    · simp [hp, add_comm]
    · simp [hp, add_comm]

/-- If the values of `c` span `M` over `K`, the commutator subgroup is `{(0, x)}`. -/
theorem commutator_eq_set (h2 : (2 : K) ≠ 0)
    (hspan : Submodule.span K (Set.range fun p : U × U => c p.1 p.2) = ⊤) :
    ((commutator (Heis c) : Subgroup (Heis c)) : Set (Heis c)) = {p | p.u = 0} := by
  let H0 : Subgroup (Heis c) :=
    { carrier := {p | p.u = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        show a.u + b.u = 0
        rw [ha, hb, add_zero]
      inv_mem' := fun {a} ha => by
        show -a.u = 0
        rw [ha, neg_zero] }
  have hsub : commutator (Heis c) ≤ H0 := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨p, q, rfl⟩
    show (p * q * p⁻¹ * q⁻¹).u = 0
    rw [commutator_eq h2]
  ext p
  constructor
  · intro hp
    exact hsub hp
  · intro hp
    have hx : p.x ∈ AddSubmonoid.closure (Set.range fun p : U × U => c p.1 p.2) := by
      have h := (Submodule.span_eq_closure (R := K)
        (s := Set.range fun p : U × U => c p.1 p.2)) ▸
          (show p.x ∈ (Submodule.span K (Set.range fun p : U × U => c p.1 p.2)).toAddSubmonoid
            by rw [hspan]; trivial)
      refine AddSubmonoid.closure_mono ?_ h
      rintro _ ⟨t, -, _, ⟨⟨u, u'⟩, rfl⟩, rfl⟩
      exact ⟨⟨t • u, u'⟩, by simp⟩
    have key : ∀ x ∈ AddSubmonoid.closure (Set.range fun p : U × U => c p.1 p.2),
        (⟨0, x⟩ : Heis c) ∈ commutator (Heis c) := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨⟨u, u'⟩, rfl⟩ := hx
        rw [← commutator_eq h2 ⟨u, 0⟩ ⟨u', 0⟩]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      | zero => exact Subgroup.one_mem _
      | add x y _ _ hx hy =>
        have := Subgroup.mul_mem _ hx hy
        convert this using 1
        refine Heis.ext ?_ ?_ <;> simp
    have hp' : p = ⟨0, p.x⟩ := Heis.ext hp rfl
    rw [SetLike.mem_coe, hp']
    exact key _ hx

/-- `Heis c` is in bijection with `U × M`. -/
def equivProd : Heis c ≃ U × M :=
  ⟨fun p => (p.u, p.x), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance [Finite U] [Finite M] : Finite (Heis c) := Finite.of_equiv _ equivProd.symm

/-- An automorphism of `Heis c` from linear automorphisms of `U` and `M` compatible with `c`. -/
def autOf (eU : U ≃ₗ[K] U) (eM : M ≃ₗ[K] M) (h : ∀ u u', c (eU u) (eU u') = eM (c u u')) :
    Heis c ≃* Heis c where
  toFun p := ⟨eU p.u, eM p.x⟩
  invFun p := ⟨eU.symm p.u, eM.symm p.x⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' p q := by
    refine Heis.ext ?_ ?_
    · exact map_add eU p.u q.u
    · show eM (p.x + q.x + (2 : K)⁻¹ • c p.u q.u) =
        eM p.x + eM q.x + (2 : K)⁻¹ • c (eU p.u) (eU q.u)
      rw [map_add, map_add, map_smul, h]

end Heis

end Heis

/-! ### Linear automorphisms from a representation -/

section RepAut

variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- `ρ g` as a linear automorphism. -/
def repLinEquiv (ρ : Representation K G V) (g : G) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

theorem repLinEquiv_apply (ρ : Representation K G V) (g : G) (v : V) :
    repLinEquiv ρ g v = ρ g v := rfl

/-- The direct sum of two representations. -/
def repProd {W : Type} [AddCommGroup W] [Module K W] (ρ : Representation K G V)
    (σ : Representation K G W) : Representation K G (V × W) where
  toFun g := LinearMap.prodMap (ρ g) (σ g)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

theorem repProd_apply {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (σ : Representation K G W) (g : G) (v : V × W) :
    repProd ρ σ g v = (ρ g v.1, σ g v.2) := rfl

end RepAut

/-! ### The data of `Q` -/

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-- The data defining `Q(π_φ, σ_Φ)` over a field `K`: a `p^β`-th root of unity `ζ`
(primitive in the application), `φ : 𝔽_p → K`, and an odd `Φ : 𝔽_p² → K`. -/
structure QParams (K : Type) [Field K] where
  ζ : K
  hζ : ζ ^ p ^ gammaP p = 1
  φ : ZMod p → K
  Φ : ZMod p × ZMod p → K
  hΦ : ∀ ab, Φ (-ab) = -Φ ab
  h2 : (2 : K) ≠ 0

variable {p} {K : Type} [Field K] (D : QParams p K)

/-- `U = U₁ ⊕ U₂`, in coordinates. -/
abbrev UQ (p : ℕ) (K : Type) : Type := (ZMod p → K) × (ZMod p × ZMod p → K)
/-- `M = T₁ ⊕ T₂`, in coordinates. -/
abbrev MQ (p : ℕ) (K : Type) : Type := (ZMod p × ZMod p → K) × (ZMod p × ZMod p → K)

/-- The commutator map `c(u,u') = (π_φ(u₁,u₂') - π_φ(u₁',u₂), σ_Φ(u₂,u₂'))`. -/
def cQ : UQ p K →ₗ[K] UQ p K →ₗ[K] MQ p K :=
  LinearMap.mk₂ K
    (fun u u' => (piMap p K D.φ u.1 u'.2 - piMap p K D.φ u'.1 u.2, sigmaMap p K D.Φ u.2 u'.2))
    (by intro u u' v; ext; simp; abel; simp)
    (by intro r u v; ext; all_goals simp [smul_sub])
    (by intro u v v'; ext; simp; abel; simp)
    (by intro r u v; ext; all_goals simp [smul_sub])

omit [Fact (p ≠ 2)] in
theorem cQ_apply (u u' : UQ p K) :
    cQ D u u' = (piMap p K D.φ u.1 u'.2 - piMap p K D.φ u'.1 u.2, sigmaMap p K D.Φ u.2 u'.2) :=
  rfl

omit [Fact (p ≠ 2)] in
theorem cQ_self (u : UQ p K) : cQ D u u = 0 := by
  rw [cQ_apply, sub_self, sigmaMap_self p K D.h2 D.hΦ]; rfl

instance cQ_alt : Fact (∀ u, cQ D u u = 0) := ⟨cQ_self D⟩

/-- The group `Q = Q(π_φ, σ_Φ)`. -/
abbrev Q : Type := Heis (cQ D)

/-- The representation of `P̄` on `U = U₁ ⊕ U₂` (`U₁ = U[1]`, `U₂ = V₁[1]`). -/
def rhoU : Representation K (Pbar p) (UQ p K) :=
  repProd (monoRepBar (dU p) D.hζ) (monoRepBar (dV p 1 1) D.hζ)

/-- The representation of `P̄` on `M = T₁ ⊕ T₂` (`T₁ = V₁[2]`, `T₂ = V₂[2]`). -/
def rhoM : Representation K (Pbar p) (MQ p K) :=
  repProd (monoRepBar (dV p 1 2) D.hζ) (monoRepBar (dV p 2 2) D.hζ)

theorem cQ_equivariant (g : Pbar p) (u u' : UQ p K) :
    cQ D (rhoU D g u) (rhoU D g u') = rhoM D g (cQ D u u') := by
  induction g using QuotientGroup.induction_on with
  | H g =>
  simp only [rhoU, rhoM, repProd_apply, cQ_apply, monoRepBar_mk,
    piMap_equivariant, sigmaMap_equivariant, map_sub]

/-- The action of `P̄` on `Q`, `(u, x)^g = (ug, xg)`. -/
def actQ : Pbar p →* MulAut (Q D) where
  toFun g := Heis.autOf (repLinEquiv (rhoU D) g) (repLinEquiv (rhoM D) g)
    (fun u u' => cQ_equivariant D g u u')
  map_one' := by
    ext q <;> simp [Heis.autOf, repLinEquiv_apply]
  map_mul' g h := by
    ext q <;> simp [Heis.autOf, repLinEquiv_apply]

theorem actQ_apply (g : Pbar p) (q : Q D) : actQ D g q = ⟨rhoU D g q.u, rhoM D g q.x⟩ := rfl

/-! ### Lemma 6.5(a): order and exponent -/

omit [Fact (p ≠ 2)] in
theorem card_Q {q f : ℕ} (hK : Nat.card K = q ^ f) :
    Nat.card (Q D) = q ^ (f * (p + 3 * p ^ 2)) := by
  rw [Nat.card_congr Heis.equivProd, Nat.card_prod, Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_fun, Nat.card_prod, Nat.card_zmod, hK]
  ring

omit [Fact (p ≠ 2)] in
theorem pow_char_Q {q : ℕ} [CharP K q] (x : Q D) : x ^ q = 1 := by
  rw [Heis.pow_eq]
  have hq : ∀ {V : Type} [AddCommGroup V] [Module K V] (v : V), q • v = 0 := by
    intro V _ _ v
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K q, zero_smul]
  exact Heis.ext (hq x.u) (hq x.x)

/-! ### Lemma 6.5(a): `Z(Q) = Q' = M` -/

section Single

variable (p K)

omit [Fact (p ≠ 2)] in
theorem piMap_single_left (φ : ZMod p → K) (m₀ : ZMod p) (f₂ : ZMod p × ZMod p → K)
    (y : ZMod p × ZMod p) :
    piMap p K φ (Pi.single m₀ 1) f₂ y = φ (m₀ - y.2 - 1) * f₂ (y.1 - m₀ + y.2 + 1, y.2 + 1) := by
  rw [piMap_apply, Finset.sum_eq_single m₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fact (p ≠ 2)] in
theorem piMap_single_right (φ : ZMod p → K) (f₁ : ZMod p → K) (i j m₀ : ZMod p) :
    piMap p K φ f₁ (Pi.single (i, j) 1) (i + m₀ - j, j - 1) = φ (m₀ - j) * f₁ m₀ := by
  rw [piMap_apply, Finset.sum_eq_single m₀]
  · have e : (i + m₀ - j - m₀ + (j - 1) + 1, j - 1 + 1) = (i, j) := Prod.ext (by ring) (by ring)
    simp only [e, Pi.single_eq_same, mul_one]; rw [show m₀ - (j - 1) - 1 = m₀ - j by ring]
  · intro b _ hb
    have e : (i + m₀ - j - b + (j - 1) + 1, j - 1 + 1) ≠ (i, j) := by
      intro h; apply hb
      have := congrArg Prod.fst h; simp only at this; linear_combination -this
    rw [Pi.single_eq_of_ne e, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fact (p ≠ 2)] in
/-- `π_φ(u_{m₀} ⊗ e_{ij}) = φ(m₀ - j) e_{i+m₀-j, j-1}`. -/
theorem piMap_single_single (φ : ZMod p → K) (m₀ i j : ZMod p) :
    piMap p K φ (Pi.single m₀ 1) (Pi.single (i, j) 1) =
      φ (m₀ - j) • Pi.single (i + m₀ - j, j - 1) 1 := by
  ext y
  rw [piMap_single_left]
  by_cases hy : y = (i + m₀ - j, j - 1)
  · subst hy
    have e : (i + m₀ - j - m₀ + (j - 1) + 1, j - 1 + 1) = (i, j) := Prod.ext (by ring) (by ring)
    simp only [e, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]; congr 1; ring
  · have e : (y.1 - m₀ + y.2 + 1, y.2 + 1) ≠ (i, j) := by
      intro h; apply hy
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp only at h1 h2
      exact Prod.ext (by linear_combination h1 - h2) (by linear_combination h2)
    rw [Pi.single_eq_of_ne e, mul_zero, Pi.smul_apply, Pi.single_eq_of_ne hy, smul_zero]

theorem xp_sub_xm (y ab : ZMod p × ZMod p) : xp p y ab - xm p y ab = ab := by
  have h2 := two_ne_zero_zmod p
  simp only [xp, xm, Prod.mk_sub_mk]
  exact Prod.ext (by simp only; field_simp; ring) (by simp only; field_simp; ring)

theorem xp_add_xm (y ab : ZMod p × ZMod p) :
    (xp p y ab).2 + (xm p y ab).2 = 2 * y.2 ∧
      (xp p y ab).1 + (xm p y ab).1 = 2 * y.1 + ab.2 ^ 2 / 4 := by
  have h2 := two_ne_zero_zmod p
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  simp only [xp, xm]
  exact ⟨by ring, by field_simp; ring⟩

/-- The indices `(xp y ab, xm y ab)` determine `y` and `ab`. -/
theorem xp_xm_inj {y y' ab ab' : ZMod p × ZMod p} (h1 : xp p y' ab' = xp p y ab)
    (h2 : xm p y' ab' = xm p y ab) : ab' = ab ∧ y' = y := by
  have hab : ab' = ab := by rw [← xp_sub_xm p y' ab', ← xp_sub_xm p y ab, h1, h2]
  subst hab
  have two := two_ne_zero_zmod p
  obtain ⟨e2, e1⟩ := xp_add_xm p y ab'
  obtain ⟨e2', e1'⟩ := xp_add_xm p y' ab'
  rw [h1, h2] at e1' e2'
  refine ⟨rfl, Prod.ext ?_ ?_⟩
  · have : 2 * y'.1 = 2 * y.1 := by linear_combination e1 - e1'
    exact mul_left_cancel₀ two this
  · have : 2 * y'.2 = 2 * y.2 := by linear_combination e2 - e2'
    exact mul_left_cancel₀ two this

/-- `σ_Φ(e_{xp y ab} ∧ e_{xm y ab}) = Φ(ab) e'_y`. -/
theorem sigmaMap_single_single (Φ : ZMod p × ZMod p → K) (y ab : ZMod p × ZMod p) :
    sigmaMap p K Φ (Pi.single (xp p y ab) 1) (Pi.single (xm p y ab) 1) = Φ ab • Pi.single y 1 := by
  ext y'
  rw [sigmaMap_apply]
  by_cases hy : y' = y
  · subst hy
    rw [Finset.sum_eq_single ab]
    · simp
    · intro b _ hb
      by_cases h1 : xp p y' b = xp p y' ab
      · have h2 : xm p y' b ≠ xm p y' ab := fun h2 => hb (xp_xm_inj p h1 h2).1
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [hy]
    · intro b _
      by_cases h1 : xp p y' b = xp p y ab
      · have h2 : xm p y' b ≠ xm p y ab := fun h2 => hy (xp_xm_inj p h1 h2).2
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]

end Single

omit [Fact (p ≠ 2)] in
/-- The radical of `c` is `0` if `φ ≠ 0`. -/
theorem cQ_radical (hφ : ∃ x, D.φ x ≠ 0) (u : UQ p K) (hu : ∀ u', cQ D u u' = 0) : u = 0 := by
  obtain ⟨x₀, hx₀⟩ := hφ
  refine Prod.ext (funext fun m₀ => ?_) (funext fun ij => ?_)
  · have h := congrArg (fun v : MQ p K => v.1 (0 + m₀ - (m₀ - x₀), m₀ - x₀ - 1))
      (hu (0, Pi.single (0, m₀ - x₀) 1))
    simp only [cQ_apply, LinearMap.map_zero₂, sub_zero, piMap_single_right] at h
    rw [show m₀ - (m₀ - x₀) = x₀ by ring] at h
    exact (mul_eq_zero.1 h).resolve_left hx₀
  · obtain ⟨i, j⟩ := ij
    have h := congrArg (fun v : MQ p K => v.1 (i + x₀, j - 1))
      (hu (Pi.single (j + x₀) 1, 0))
    simp only [cQ_apply, map_zero, zero_sub, Pi.neg_apply, piMap_single_left, Prod.fst_zero,
      Pi.zero_apply, neg_eq_zero] at h
    rw [show j + x₀ - (j - 1) - 1 = x₀ by ring,
      show (i + x₀ - (j + x₀) + (j - 1) + 1, j - 1 + 1) = (i, j) from
        Prod.ext (by ring) (by ring)] at h
    exact (mul_eq_zero.1 h).resolve_left hx₀

/-- The values of `c` span `M` if `φ ≠ 0` and `Φ ≠ 0`. -/
theorem cQ_span (hφ : ∃ x, D.φ x ≠ 0) (hΦ : ∃ ab, D.Φ ab ≠ 0) :
    Submodule.span K (Set.range fun u : UQ p K × UQ p K => cQ D u.1 u.2) = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hφ
  obtain ⟨ab₀, hab₀⟩ := hΦ
  rw [eq_top_iff]
  have hmem : ∀ a b : UQ p K,
      cQ D a b ∈ Submodule.span K (Set.range fun u : UQ p K × UQ p K => cQ D u.1 u.2) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  generalize Submodule.span K (Set.range fun u : UQ p K × UQ p K => cQ D u.1 u.2) = S at hmem ⊢
  have h1 : ∀ y, ((Pi.single y 1 : ZMod p × ZMod p → K), (0 : ZMod p × ZMod p → K)) ∈ S := by
    intro y
    have hc : cQ D (Pi.single (y.2 + 1 + x₀) 1, 0) (0, Pi.single (y.1 - x₀, y.2 + 1) 1) =
        D.φ x₀ • ((Pi.single y 1 : ZMod p × ZMod p → K), (0 : ZMod p × ZMod p → K)) := by
      rw [cQ_apply]
      simp only [sub_zero, map_zero, piMap_single_single]
      rw [show y.2 + 1 + x₀ - (y.2 + 1) = x₀ by ring,
        show (y.1 - x₀ + (y.2 + 1 + x₀) - (y.2 + 1), y.2 + 1 - 1) = y from
          Prod.ext (by ring) (by ring)]
      simp
    have := hmem (Pi.single (y.2 + 1 + x₀) 1, 0) (0, Pi.single (y.1 - x₀, y.2 + 1) 1)
    rw [hc] at this
    simpa [smul_smul, inv_mul_cancel₀ hx₀] using S.smul_mem (D.φ x₀)⁻¹ this
  have h2 : ∀ y, ((0 : ZMod p × ZMod p → K), (Pi.single y 1 : ZMod p × ZMod p → K)) ∈ S := by
    intro y
    have hc : cQ D (0, Pi.single (xp p y ab₀) 1) (0, Pi.single (xm p y ab₀) 1) =
        D.Φ ab₀ • ((0 : ZMod p × ZMod p → K), (Pi.single y 1 : ZMod p × ZMod p → K)) := by
      rw [cQ_apply]
      simp only [map_zero, LinearMap.zero_apply, sub_zero, sigmaMap_single_single]
      simp
    have := hmem (0, Pi.single (xp p y ab₀) 1) (0, Pi.single (xm p y ab₀) 1)
    rw [hc] at this
    simpa [smul_smul, inv_mul_cancel₀ hab₀] using S.smul_mem (D.Φ ab₀)⁻¹ this
  rintro ⟨v₁, v₂⟩ -
  have e : ((v₁, v₂) : MQ p K) = ∑ y, v₁ y • ((Pi.single y 1 : ZMod p × ZMod p → K), 0) +
      ∑ y, v₂ y • ((0 : ZMod p × ZMod p → K), (Pi.single y 1 : ZMod p × ZMod p → K)) := by
    refine Prod.ext ?_ ?_
    · ext z; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · ext z; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact S.add_mem (S.sum_mem fun y _ => S.smul_mem _ (h1 y))
    (S.sum_mem fun y _ => S.smul_mem _ (h2 y))

omit [Fact (p ≠ 2)] in
/-- Lemma 6.5(a): `Z(Q) = M`. -/
theorem center_Q (hφ : ∃ x, D.φ x ≠ 0) :
    (Subgroup.center (Q D) : Set (Q D)) = {x | x.u = 0} :=
  Heis.center_eq D.h2 (cQ_radical D hφ)

/-- Lemma 6.5(a): `Q' = M`. -/
theorem commutator_Q (hφ : ∃ x, D.φ x ≠ 0) (hΦ : ∃ ab, D.Φ ab ≠ 0) :
    ((commutator (Q D) : Subgroup (Q D)) : Set (Q D)) = {x | x.u = 0} :=
  Heis.commutator_eq_set D.h2 (cQ_span D hφ hΦ)

/-! ### Lemma 6.5(b): faithfulness; the action of `z = ā^(p^(β-1))` (Subsection 7.2) -/

section Faithful

variable {ζ : K}

omit [Fact (p ≠ 2)] in
theorem omg_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ (p ^ gammaP p)) :
    IsPrimitiveRoot (omg p ζ) p := by
  have e : p ^ gammaP p = p ^ (gammaP p - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (gammaP_pos p)]
  have h := hζ.pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (Dvd.intro _ e.symm)
  rwa [e, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)] at h

omit [Fact (p ≠ 2)] in
/-- `x ↦ ξ^(x.val)` detects `0` on `ZMod n` when `ξ` is a primitive `n`-th root of unity. -/
theorem pow_val_eq_one_iff {n : ℕ} [NeZero n] {ξ : K} (hξ : IsPrimitiveRoot ξ n) (x : ZMod n) :
    ξ ^ x.val = 1 ↔ x = 0 := by
  rw [hξ.pow_eq_one_iff_dvd]
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]; exact h
  · rintro rfl; simp

omit [Fact (p ≠ 2)] in
theorem wco_eq_zero {γ : R p 3} (h : wco p γ = 0) : γ = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective γ
  rw [wco_mk] at h
  simp only [Prod.mk_eq_zero] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  interval_cases d
  · exact h.1
  · exact h.2.1
  · exact h.2.2

variable {ι : Type} [AddCommGroup ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem monoCoef_eq_one (hζ : ζ ^ p ^ gammaP p = 1) (Dm : MonoData p ι) {x : P p}
    (hx : monoRep Dm hζ x = 1) (y : ι) : monoCoef Dm ζ x y = 1 := by
  have h := congrArg (fun F : (ι → K) →ₗ[K] (ι → K) => F (fun _ => 1) y) hx
  simpa [monoRep_apply] using h

omit [DecidableEq ι] in
theorem monoCoef_ne_zero (hζ : IsPrimitiveRoot ζ (p ^ gammaP p)) (Dm : MonoData p ι) (x : P p)
    (y : ι) : monoCoef Dm ζ x y ≠ 0 := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  simp only [monoCoef, omg]
  exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (pow_ne_zero _ h0))

theorem shift_eq_zero (hζ : IsPrimitiveRoot ζ (p ^ gammaP p)) (Dm : MonoData p ι) {x : P p}
    (hx : monoRep Dm hζ.pow_eq_one x = 1) : Dm.shift (eC p x.right) = 0 := by
  by_contra hne
  have h := congrArg (fun F : (ι → K) →ₗ[K] (ι → K) => F (Pi.single 0 1) (Dm.shift (eC p x.right)))
    hx
  simp only [monoRep_apply, sub_self, Pi.single_eq_same, mul_one, one_apply_eq_self,
    Pi.single_eq_of_ne hne] at h
  exact monoCoef_ne_zero hζ Dm x _ h

/-- Lemma 6.5(b), on `P`: if `x ∈ P` acts trivially on `U₁` and on `U₂`, then `x ∈ N`. -/
theorem mem_N_of_trivial (hζ : IsPrimitiveRoot ζ (p ^ gammaP p)) {x : P p}
    (hU : monoRep (dU p) hζ.pow_eq_one x = 1) (hV : monoRep (dV p 1 1) hζ.pow_eq_one x = 1) :
    x ∈ N p := by
  have hω := omg_isPrimitiveRoot hζ
  have hω1 := omg_pow_p p hζ.pow_eq_one
  have hδ : eC p x.right = 0 := shift_eq_zero hζ (dV p 1 1) hV
  set A := (Multiplicative.toAdd x.right).1
  set a := wco p (Multiplicative.toAdd x.left).2.2
  set Z := ζ ^ (1 * A.val) with hZdef
  have cU : ∀ m, Z * omg p ζ ^ (a.2.1 - m * a.1).val = 1 := fun m =>
    monoCoef_eq_one hζ.pow_eq_one (dU p) hU m
  have cV : ∀ y : ZMod p × ZMod p, Z * omg p ζ ^ (1 * ell p y a).val = 1 := fun y =>
    monoCoef_eq_one hζ.pow_eq_one (dV p 1 1) hV y
  have h0 : Z * omg p ζ ^ a.2.1.val = 1 := by simpa using cU 0
  have ha0 : a.1 = 0 := by
    have h1 := cU 1
    rw [show a.2.1 - 1 * a.1 = a.2.1 + -a.1 by ring, pow_val_add hω1, ← mul_assoc, h0, one_mul,
      pow_val_eq_one_iff hω, neg_eq_zero] at h1
    exact h1
  have hV' : ∀ j : ZMod p, Z * omg p ζ ^ (a.2.2 - j * a.2.1).val = 1 := by
    intro j; simpa [ell_apply, ha0] using cV (0, j)
  have g0 : Z * omg p ζ ^ a.2.2.val = 1 := by simpa using hV' 0
  have ha1 : a.2.1 = 0 := by
    have g1 := hV' 1
    rw [show a.2.2 - 1 * a.2.1 = a.2.2 + -a.2.1 by ring, pow_val_add hω1, ← mul_assoc, g0,
      one_mul, pow_val_eq_one_iff hω, neg_eq_zero] at g1
    exact g1
  have hZ : Z = 1 := by simpa [ha1] using h0
  have hA : A = 0 := by
    rw [hZdef, one_mul, pow_val_eq_one_iff hζ] at hZ; exact hZ
  have ha2 : a.2.2 = 0 := by
    rw [hZ, one_mul, pow_val_eq_one_iff hω] at g0; exact g0
  have ha : a = 0 := Prod.ext ha0 (Prod.ext ha1 ha2)
  rw [mem_N]
  refine ⟨?_, hA, congrArg Prod.fst hδ, congrArg Prod.snd hδ⟩
  exact congrArg Multiplicative.ofAdd (wco_eq_zero ha)

/-- Lemma 6.5(b): `P̄` acts faithfully on `U`. -/
theorem rhoU_injective (hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p)) {g : Pbar p}
    (hg : rhoU D g = 1) : g = 1 := by
  induction g using QuotientGroup.induction_on with
  | H x =>
  rw [QuotientGroup.eq_one_iff]
  have h1 : monoRep (dU p) hζ.pow_eq_one x = 1 := by
    refine LinearMap.ext fun f => funext fun y => ?_
    have := congrArg (fun F : UQ p K →ₗ[K] UQ p K => (F (f, 0)).1 y) hg
    simpa [rhoU, repProd_apply, monoRepBar_mk] using this
  have h2 : monoRep (dV p 1 1) hζ.pow_eq_one x = 1 := by
    refine LinearMap.ext fun f => funext fun y => ?_
    have := congrArg (fun F : UQ p K →ₗ[K] UQ p K => (F (0, f)).2 y) hg
    simpa [rhoU, repProd_apply, monoRepBar_mk] using this
  exact mem_N_of_trivial hζ h1 h2

/-- Lemma 6.5(b): `P̄` acts faithfully on `Q`. -/
theorem actQ_injective (hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p)) :
    Function.Injective (actQ D) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply rhoU_injective D hζ
  refine LinearMap.ext fun u => ?_
  have := congrArg (fun F : MulAut (Q D) => (F ⟨u, 0⟩).u) hg
  simpa [actQ_apply] using this

/-- `N = C_P(Q)`: `x ∈ P` acts trivially on `Q` if and only if `x ∈ N`. -/
theorem actQ_mk_eq_one_iff (hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p)) (x : P p) :
    actQ D (x : Pbar p) = 1 ↔ x ∈ N p := by
  rw [← QuotientGroup.eq_one_iff]
  exact (injective_iff_map_eq_one' _).1 (actQ_injective D hζ) _

omit [DecidableEq ι] in
theorem monoRep_a (hζ : ζ ^ p ^ gammaP p = 1) (Dm : MonoData p ι) (f : ι → K) :
    monoRep Dm hζ (a p) f = ζ ^ Dm.n • f := by
  ext y
  have h1 : (Multiplicative.toAdd (a p).right).1.val = 1 := val_one_of_one_lt (one_lt_pow_gammaP p)
  have h2 : eC p (a p).right = 0 := by simp [eC, a, ofC]
  have h3 : (Multiplicative.toAdd (a p).left).2.2 = 0 := rfl
  simp [monoRep_apply, monoCoef, h1, h2, h3, mul_comm]

omit [DecidableEq ι] in
theorem monoRep_a_pow (hζ : ζ ^ p ^ gammaP p = 1) (Dm : MonoData p ι) (k : ℕ) (f : ι → K) :
    monoRep Dm hζ (a p ^ k) f = (ζ ^ Dm.n) ^ k • f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a p) k, map_mul, mul_apply_eq_comp, monoRep_a, map_smul, ih, smul_smul,
      ← pow_succ']

/-- `z = ā^(p^(β-1))`. -/
def zbar : Pbar p := (a p : Pbar p) ^ p ^ (gammaP p - 1)

theorem zbar_eq : (zbar (p := p)) = ((a p ^ p ^ (gammaP p - 1) : P p) : Pbar p) := by
  rw [zbar, QuotientGroup.mk_pow]

/-- `z` acts on `U` as `ω` (paper, start of Subsection 7.2). -/
theorem rhoU_zbar (u : UQ p K) : rhoU D (zbar (p := p)) u = omg p D.ζ • u := by
  rw [zbar_eq]
  refine Prod.ext ?_ ?_
  · show monoRep (dU p) D.hζ (a p ^ p ^ (gammaP p - 1)) u.1 = _
    rw [monoRep_a_pow, show (dU p).n = 1 from rfl, pow_one]; rfl
  · show monoRep (dV p 1 1) D.hζ (a p ^ p ^ (gammaP p - 1)) u.2 = _
    rw [monoRep_a_pow, show (dV p 1 1).n = 1 from rfl, pow_one]; rfl

/-- `z` acts on `M` as `ω²` (paper, start of Subsection 7.2). -/
theorem rhoM_zbar (x : MQ p K) : rhoM D (zbar (p := p)) x = omg p D.ζ ^ 2 • x := by
  rw [zbar_eq]
  have e : (D.ζ ^ 2) ^ p ^ (gammaP p - 1) = omg p D.ζ ^ 2 := by
    rw [omg, ← pow_mul, ← pow_mul, mul_comm]
  refine Prod.ext ?_ ?_
  · show monoRep (dV p 1 2) D.hζ (a p ^ p ^ (gammaP p - 1)) x.1 = _
    rw [monoRep_a_pow, show (dV p 1 2).n = 2 from rfl, e]; rfl
  · show monoRep (dV p 2 2) D.hζ (a p ^ p ^ (gammaP p - 1)) x.2 = _
    rw [monoRep_a_pow, show (dV p 2 2).n = 2 from rfl, e]; rfl

end Faithful

end OddIso

end
