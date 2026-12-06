module

public import OddIso.Q2
public import OddIso.Hyper
public import OddIso.Grading
public import OddIso.Adm.Final

@[expose] public section

/-!
# (Q2′) for the explicit `Q` (Lemma 6.5(c), character-free)

For `Q = Q(D)` with centre `M` and `U = Q/M` (both `k`-spaces, hence `𝔽_q`-spaces), the
idempotents

* `η_H = ε_H - ε_M` for the `𝔽_q`-hyperplanes `H` of `M` (`etaMap`, injective version), and
* `η_{H'} = ε_{π⁻¹H'} - ε_Q` for the `𝔽_q`-hyperplanes `H'` of `U` (`etaComap`, surjective
  version)

are central in `ℚQ`, pairwise orthogonal, with sum `1 - ε_Q`, and have denominators dividing
`|Q|`. `P̄` permutes them. If `g ∈ P̄` fixes one of them and `ψ̄(g) ≠ 0`, write `g = ā^n w` with
`w ∈ W₀`; then `g^{p^τ} = ā^{n p^τ}` acts on `M` (resp. `U`) as the scalar `λ = ζ^{2 n p^τ}`
(resp. `ζ^{n p^τ}`), a primitive `p^{γ-τ}`-th root of unity, and maps the hyperplane into
itself, so `λ ∈ 𝔽_q` (`IsHyperplane.mem_range_algebraMap_of_smul_mem`), contradicting
`not_mem_of_order`. Grading the orbits by `ψ̄` (`exists_orbit_grading`) gives the `E_k`.
-/

noncomputable section

namespace OddIso

open MonoidAlgebra

/-! ### Generic lemmas -/

section Generic

variable {G : Type} [Group G] [Finite G]

/-- `|G| ε_L` has integral coefficients. -/
theorem card_smul_epsIdem_mem (L : Subgroup G) :
    Nat.card G • epsIdem L ∈ Submodule.span ℤ (Set.range (MonoidAlgebra.of ℚ G)) := by
  let _ := Fintype.ofFinite L
  have hL : (Nat.card L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have e : Nat.card G • epsIdem L = L.index • ∑ x : L, MonoidAlgebra.of ℚ G (x : G) := by
    unfold epsIdem
    rw [← L.card_mul_index, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ L.index,
      smul_smul, Nat.cast_mul, mul_comm (Nat.card L : ℚ), mul_assoc, mul_inv_cancel₀ hL, mul_one]
  rw [e]
  exact Submodule.smul_of_tower_mem _ _
    (Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨x, rfl⟩)

end Generic

section HypAct

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
  {G : Type*} [Group G] (ρ : G →* (V ≃ₗ[F] V))

variable (F V) in
/-- The hyperplanes of `V`, as a type. -/
abbrev Hyp : Type _ := {H : Submodule F V // H ∈ hyperplanes F V}

/-- `G` permutes the hyperplanes. -/
def hypSMul (g : G) (H : Hyp F V) : Hyp F V :=
  ⟨H.1.map (ρ g : V →ₗ[F] V),
    mem_hyperplanes.2 ((mem_hyperplanes.1 H.2).map_linearEquiv (ρ g))⟩

theorem hypSMul_val (g : G) (H : Hyp F V) : (hypSMul ρ g H).1 = H.1.map (ρ g : V →ₗ[F] V) :=
  rfl

theorem hypSMul_one (H : Hyp F V) : hypSMul ρ 1 H = H := by
  refine Subtype.ext ?_
  rw [hypSMul_val, map_one]
  exact Submodule.map_id H.1

theorem hypSMul_mul (g h : G) (H : Hyp F V) :
    hypSMul ρ (g * h) H = hypSMul ρ g (hypSMul ρ h H) := by
  refine Subtype.ext ?_
  rw [hypSMul_val, hypSMul_val, hypSMul_val, map_mul, ← Submodule.map_comp]
  rfl

theorem hypSMul_pow_of_fixed {g : G} {H : Hyp F V} (hg : hypSMul ρ g H = H) (n : ℕ) :
    hypSMul ρ (g ^ n) H = H := by
  induction n with
  | zero => rw [pow_zero, hypSMul_one]
  | succ n ih => rw [pow_succ, hypSMul_mul, hg, ih]

/-- If `g` fixes `H`, then `g` maps `H` into itself. -/
theorem mem_of_hypSMul_fixed {g : G} {H : Hyp F V} (hg : hypSMul ρ g H = H) {v : V}
    (hv : v ∈ H.1) : ρ g v ∈ H.1 := by
  have : ρ g v ∈ (hypSMul ρ g H).1 := Submodule.mem_map_of_mem hv
  rwa [hg] at this

end HypAct

/-! ### The homomorphisms `π : Q → U` and `ι : M → Q` -/

variable {p q : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] [hq : Fact q.Prime]

section QMaps

variable (D : QParams p (kF p q))

/-- `π : Q → U`. -/
def piQ : Q D →* Multiplicative (UQ p (kF p q)) where
  toFun x := Multiplicative.ofAdd x.u
  map_one' := rfl
  map_mul' _ _ := rfl

theorem piQ_surjective : Function.Surjective (piQ D) := fun u =>
  ⟨⟨Multiplicative.toAdd u, 0⟩, rfl⟩

/-- `ι : M → Q`. -/
def iotaQ : Multiplicative (MQ p (kF p q)) →* Q D where
  toFun x := ⟨0, Multiplicative.toAdd x⟩
  map_one' := rfl
  map_mul' x y := Heis.ext (by simp) (by simp)

theorem iotaQ_injective : Function.Injective (iotaQ D) := fun x y h =>
  Multiplicative.toAdd.injective (congrArg Heis.x h)

theorem ker_piQ : (piQ D).ker = (iotaQ D).range := by
  ext x
  constructor
  · intro hx
    refine ⟨Multiplicative.ofAdd x.x, Heis.ext ?_ rfl⟩
    exact (congrArg Multiplicative.toAdd hx).symm
  · rintro ⟨y, rfl⟩
    rfl

/-- `P̄` on `U`, by `𝔽_q`-linear automorphisms. -/
def rhoUq : Pbar p →* (UQ p (kF p q) ≃ₗ[ZMod q] UQ p (kF p q)) where
  toFun g := (repLinEquiv (rhoU D) g).restrictScalars (ZMod q)
  map_one' := by ext u <;> simp [repLinEquiv_apply]
  map_mul' g h := by ext u <;> simp [repLinEquiv_apply, map_mul]

/-- `P̄` on `M`, by `𝔽_q`-linear automorphisms. -/
def rhoMq : Pbar p →* (MQ p (kF p q) ≃ₗ[ZMod q] MQ p (kF p q)) where
  toFun g := (repLinEquiv (rhoM D) g).restrictScalars (ZMod q)
  map_one' := by ext u <;> simp [repLinEquiv_apply]
  map_mul' g h := by ext u <;> simp [repLinEquiv_apply, map_mul]

theorem rhoUq_apply (g : Pbar p) (u : UQ p (kF p q)) : rhoUq D g u = rhoU D g u := rfl
theorem rhoMq_apply (g : Pbar p) (x : MQ p (kF p q)) : rhoMq D g x = rhoM D g x := rfl

theorem actQ_inv_apply (g : Pbar p) (x : Q D) : actQ D g (actQ D g⁻¹ x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem map_actQ_range_iotaQ (g : Pbar p) :
    (iotaQ D).range.map (actQ D g).toMonoidHom = (iotaQ D).range := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd (rhoM D g (Multiplicative.toAdd y)),
      Heis.ext (by show (0 : UQ p (kF p q)) = rhoU D g 0; rw [map_zero]) rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨actQ D g⁻¹ (iotaQ D y), ⟨Multiplicative.ofAdd (rhoM D g⁻¹ (Multiplicative.toAdd y)),
      Heis.ext (by show (0 : UQ p (kF p q)) = rhoU D g⁻¹ 0; rw [map_zero]) rfl⟩, ?_⟩
    exact actQ_inv_apply D g _

theorem map_actQ_iotaQ (g : Pbar p) (H : Submodule (ZMod q) (MQ p (kF p q))) :
    ((mulSub H).map (iotaQ D)).map (actQ D g).toMonoidHom =
      (mulSub (H.map (rhoMq D g : MQ p (kF p q) →ₗ[ZMod q] MQ p (kF p q)))).map (iotaQ D) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨Multiplicative.ofAdd (rhoM D g (Multiplicative.toAdd y)),
      (mem_mulSub).2 ⟨Multiplicative.toAdd y, (mem_mulSub).1 hy, rfl⟩, ?_⟩
    exact Heis.ext (by show (0 : UQ p (kF p q)) = rhoU D g 0; rw [map_zero]) rfl
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwy⟩ := (mem_mulSub).1 hy
    refine ⟨iotaQ D (Multiplicative.ofAdd w), ⟨Multiplicative.ofAdd w, (mem_mulSub).2 hw, rfl⟩, ?_⟩
    exact Heis.ext (by show rhoU D g 0 = (0 : UQ p (kF p q)); rw [map_zero]) hwy

theorem map_actQ_piQ (g : Pbar p) (W : Submodule (ZMod q) (UQ p (kF p q))) :
    ((mulSub W).comap (piQ D)).map (actQ D g).toMonoidHom =
      (mulSub (W.map (rhoUq D g : UQ p (kF p q) →ₗ[ZMod q] UQ p (kF p q)))).comap (piQ D) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap] at hy
    rw [Subgroup.mem_comap]
    exact (mem_mulSub).2 ⟨y.u, (mem_mulSub).1 hy, rfl⟩
  · intro hx
    rw [Subgroup.mem_comap] at hx
    obtain ⟨w, hw, hwx⟩ := (mem_mulSub).1 hx
    refine ⟨actQ D g⁻¹ x, ?_, actQ_inv_apply D g x⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    refine (mem_mulSub).2 ?_
    show rhoU D g⁻¹ x.u ∈ W
    have hx' : x.u = rhoU D g w := hwx.symm
    rw [hx']
    show (rhoU D g⁻¹ * rhoU D g) w ∈ W
    rw [← map_mul, inv_mul_cancel, map_one]
    exact hw

theorem mapDomain_actQ_epsIdem (g : Pbar p) (L : Subgroup (Q D)) :
    MonoidAlgebra.mapDomain (actQ D g) (epsIdem L) = epsIdem (L.map (actQ D g).toMonoidHom) :=
  mapDomain_epsIdem (actQ D g).toMonoidHom (actQ D g).injective L

theorem mapDomain_actQ_etaMap (g : Pbar p) (H : Submodule (ZMod q) (MQ p (kF p q))) :
    MonoidAlgebra.mapDomain (actQ D g) (etaMap (iotaQ D) H) =
      etaMap (iotaQ D) (H.map (rhoMq D g : MQ p (kF p q) →ₗ[ZMod q] MQ p (kF p q))) := by
  have e : MonoidAlgebra.mapDomain (actQ D g) (etaMap (iotaQ D) H) =
      mapDomainAlgHom ℚ ℚ (actQ D g).toMonoidHom (etaMap (iotaQ D) H) := rfl
  rw [e, etaMap, map_sub, mapDomainAlgHom_apply, mapDomainAlgHom_apply]
  unfold epsMap
  rw [MulEquiv.coe_toMonoidHom, mapDomain_actQ_epsIdem, mapDomain_actQ_epsIdem, map_actQ_iotaQ,
    map_actQ_range_iotaQ]
  rfl

theorem mapDomain_actQ_etaComap (g : Pbar p) (H : Submodule (ZMod q) (UQ p (kF p q))) :
    MonoidAlgebra.mapDomain (actQ D g) (etaComap (piQ D) H) =
      etaComap (piQ D) (H.map (rhoUq D g : UQ p (kF p q) →ₗ[ZMod q] UQ p (kF p q))) := by
  have e : MonoidAlgebra.mapDomain (actQ D g) (etaComap (piQ D) H) =
      mapDomainAlgHom ℚ ℚ (actQ D g).toMonoidHom (etaComap (piQ D) H) := rfl
  rw [e, etaComap, map_sub, mapDomainAlgHom_apply, mapDomainAlgHom_apply]
  unfold epsComap
  rw [MulEquiv.coe_toMonoidHom, mapDomain_actQ_epsIdem, mapDomain_actQ_epsIdem, map_actQ_piQ,
    Subgroup.map_top_of_surjective _ (actQ D g).surjective]
  rfl

end QMaps

/-! ### Orthogonal families -/

section Orth

variable {Ω R : Type*} [Ring R] (η : Ω → R) (hidem : ∀ ω, η ω * η ω = η ω)
  (horth : ∀ ω ω', ω ≠ ω' → η ω * η ω' = 0)
include hidem horth

theorem sum_mul_self_of_orth (S : Finset Ω) :
    (∑ ω ∈ S, η ω) * (∑ ω ∈ S, η ω) = ∑ ω ∈ S, η ω := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [Finset.sum_eq_single ω (fun ω' _ hne => horth ω ω' (Ne.symm hne)) (fun h => absurd hω h),
    hidem]

theorem sum_mul_sum_of_orth (S T : Finset Ω) (hST : Disjoint S T) :
    (∑ ω ∈ S, η ω) * (∑ ω ∈ T, η ω) = 0 := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_eq_zero fun ω hω => Finset.sum_eq_zero fun ω' hω' =>
    horth ω ω' fun e => Finset.disjoint_left.1 hST hω (by rwa [e])

end Orth

/-! ### The scalars `ā^m` -/

section Scalar

/-- `ψ̄` is `π̄` reduced mod `p`. -/
theorem toAdd_psiBar (g : Pbar p) : Multiplicative.toAdd (psiBar p g) =
    ((Multiplicative.toAdd (piBar p g)).val : ZMod p) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← map_natCast (ZMod.castHom (dvd_pow_self p (gammaP_pos p).ne') (ZMod p)),
    ZMod.natCast_zmod_val]
  rfl

/-- `g^{p^τ} = ā^{n p^τ}`, where `π̄(g) = n`. -/
theorem pow_tauP_eq (g : Pbar p) : g ^ (p ^ tauP p) =
    (a p : Pbar p) ^ ((Multiplicative.toAdd (piBar p g)).val * p ^ tauP p) := by
  have hw : ((a p : Pbar p) ^ (Multiplicative.toAdd (piBar p g)).val)⁻¹ * g ∈ W₀ p := by
    rw [W₀_eq, MonoidHom.mem_ker, map_mul, map_inv, piBar_a_pow, ZMod.natCast_zmod_val,
      ofAdd_toAdd, inv_mul_cancel]
  have hc : Commute ((a p : Pbar p) ^ (Multiplicative.toAdd (piBar p g)).val)
      (((a p : Pbar p) ^ (Multiplicative.toAdd (piBar p g)).val)⁻¹ * g) :=
    Commute.pow_left (Subgroup.mem_center_iff.1 (abar_central p) _).symm _
  calc g ^ (p ^ tauP p) = ((a p : Pbar p) ^ (Multiplicative.toAdd (piBar p g)).val *
        (((a p : Pbar p) ^ (Multiplicative.toAdd (piBar p g)).val)⁻¹ * g)) ^ (p ^ tauP p) := by
        rw [mul_inv_cancel_left]
    _ = _ := by rw [hc.mul_pow, W₀_pow_eq_one (p := p) _ hw, mul_one, ← pow_mul]

/-- If `ξ` has order `p^γ` and `p ∤ n`, then `ξ^{n p^τ}` has order `p^{γ-τ}`. -/
theorem isPrimitiveRoot_pow_tauP {K : Type*} [CommMonoid K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ (p ^ gammaP p)) {n : ℕ} (hn : ¬ p ∣ n) :
    IsPrimitiveRoot (ξ ^ (n * p ^ tauP p)) (p ^ (gammaP p - tauP p)) := by
  have h1 : IsPrimitiveRoot (ξ ^ p ^ tauP p) (p ^ (gammaP p - tauP p)) := by
    have := hξ.pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (pow_dvd_pow p (tauP_le_gammaP p))
    rwa [Nat.pow_div (tauP_le_gammaP p) hp.out.pos] at this
  rw [mul_comm, pow_mul]
  exact h1.pow_of_coprime n
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn).symm)

variable {K : Type} [Field K] (D : QParams p K)

theorem rhoU_a (u : UQ p K) : rhoU D (a p : Pbar p) u = D.ζ • u := by
  have h : (Adm.eqPM p).symm Adm.aM = (a p : Pbar p) := by
    rw [MulEquiv.symm_apply_eq, Adm.eqPM_a]
  rw [← h]
  exact Adm.rhoUM_aM D u

theorem rhoM_a (x : MQ p K) : rhoM D (a p : Pbar p) x = D.ζ ^ 2 • x := by
  have h : (Adm.eqPM p).symm Adm.aM = (a p : Pbar p) := by
    rw [MulEquiv.symm_apply_eq, Adm.eqPM_a]
  rw [← h]
  exact Adm.rhoMM_aM D x

theorem rhoU_a_pow (m : ℕ) (u : UQ p K) :
    rhoU D ((a p : Pbar p) ^ m) u = D.ζ ^ m • u := by
  induction m generalizing u with
  | zero => rw [pow_zero, pow_zero, one_smul, map_one, Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ (a p : Pbar p) m, map_mul, Module.End.mul_apply, rhoU_a, map_smul, ih, smul_smul,
      ← pow_succ' D.ζ m]

theorem rhoM_a_pow (m : ℕ) (x : MQ p K) :
    rhoM D ((a p : Pbar p) ^ m) x = (D.ζ ^ 2) ^ m • x := by
  induction m generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul, map_one, Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ (a p : Pbar p) m, map_mul, Module.End.mul_apply, rhoM_a, map_smul, ih, smul_smul,
      ← pow_succ' (D.ζ ^ 2) m]

end Scalar

/-! ### The idempotents `η_ω` -/

section Idem

variable (D : QParams p (kF p q))

/-- The index set of the `η`'s: the `𝔽_q`-hyperplanes of `M` and of `U`. -/
def Om (_D : QParams p (kF p q)) : Type :=
  Hyp (ZMod q) (MQ p (kF p q)) ⊕ Hyp (ZMod q) (UQ p (kF p q))

instance : Fintype (Om D) :=
  inferInstanceAs (Fintype (Hyp (ZMod q) (MQ p (kF p q)) ⊕ Hyp (ZMod q) (UQ p (kF p q))))

instance : MulAction (Pbar p) (Om D) where
  smul g ω := Sum.map (hypSMul (rhoMq D) g) (hypSMul (rhoUq D) g) ω
  one_smul ω := by
    rcases ω with H | H
    · exact congrArg Sum.inl (hypSMul_one _ H)
    · exact congrArg Sum.inr (hypSMul_one _ H)
  mul_smul g h ω := by
    rcases ω with H | H
    · exact congrArg Sum.inl (hypSMul_mul _ g h H)
    · exact congrArg Sum.inr (hypSMul_mul _ g h H)

/-- `η_H = ε_H - ε_M` for hyperplanes `H` of `M`, `η_{H'} = ε_{π⁻¹H'} - ε_Q` for hyperplanes
`H'` of `U`. -/
def etaQ : Om D → MonoidAlgebra ℚ (Q D) :=
  Sum.elim (fun H => etaMap (iotaQ D) H.1) (fun H => etaComap (piQ D) H.1)

theorem etaQ_idem (ω : Om D) : etaQ D ω * etaQ D ω = etaQ D ω := by
  rcases ω with H | H
  · exact etaMap_idem _ _
  · exact etaComap_idem _ _

theorem range_iotaQ_le_comap (W : Submodule (ZMod q) (UQ p (kF p q))) :
    (iotaQ D).range ≤ (mulSub W).comap (piQ D) := by
  rw [← ker_piQ]
  exact MonoidHom.ker_le_comap _ _

theorem etaMap_mul_etaComap (H : Submodule (ZMod q) (MQ p (kF p q)))
    (H' : Submodule (ZMod q) (UQ p (kF p q))) :
    etaMap (iotaQ D) H * etaComap (piQ D) H' = 0 := by
  have hR := range_iotaQ_le_comap D H'
  have hA : (mulSub H).map (iotaQ D) ≤ (iotaQ D).range := Subgroup.map_le_range _ _
  rw [etaMap, etaComap, epsMap, epsComap, sub_mul, mul_sub, mul_sub,
    epsIdem_mul_of_le_sub _ _ (hA.trans hR), epsIdem_mul_of_le_sub _ _ hR,
    epsIdem_mul_of_le_sub _ (⊤ : Subgroup (Q D)) le_top,
    epsIdem_mul_of_le_sub _ (⊤ : Subgroup (Q D)) le_top]
  simp only [sub_self]

theorem etaComap_mul_etaMap (H : Submodule (ZMod q) (MQ p (kF p q)))
    (H' : Submodule (ZMod q) (UQ p (kF p q))) :
    etaComap (piQ D) H' * etaMap (iotaQ D) H = 0 := by
  have hR := range_iotaQ_le_comap D H'
  have hA : (mulSub H).map (iotaQ D) ≤ (iotaQ D).range := Subgroup.map_le_range _ _
  rw [etaMap, etaComap, epsMap, epsComap, sub_mul, mul_sub, mul_sub,
    epsIdem_mul_of_ge _ _ (hA.trans hR), epsIdem_mul_of_ge _ _ hR,
    epsIdem_mul_of_ge _ (⊤ : Subgroup (Q D)) le_top,
    epsIdem_mul_of_ge _ (⊤ : Subgroup (Q D)) le_top]
  simp only [sub_self]

theorem etaQ_orth (ω ω' : Om D) (hne : ω ≠ ω') : etaQ D ω * etaQ D ω' = 0 := by
  rcases ω with H | H <;> rcases ω' with H' | H'
  · exact etaMap_mul_of_ne (iotaQ_injective D) (mem_hyperplanes.1 H.2)
      (mem_hyperplanes.1 H'.2) fun e => hne (congrArg Sum.inl (Subtype.ext e))
  · exact etaMap_mul_etaComap D H.1 H'.1
  · exact etaComap_mul_etaMap D H'.1 H.1
  · exact etaComap_mul_of_ne (piQ_surjective D) (mem_hyperplanes.1 H.2)
      (mem_hyperplanes.1 H'.2) fun e => hne (congrArg Sum.inr (Subtype.ext e))

theorem sum_etaQ : ∑ ω : Om D, etaQ D ω = 1 - epsIdem (⊤ : Subgroup (Q D)) := by
  have e1 : ∑ H : Hyp (ZMod q) (MQ p (kF p q)), etaMap (iotaQ D) H.1 =
      1 - epsIdem (iotaQ D).range :=
    (Finset.sum_subtype (hyperplanes (ZMod q) (MQ p (kF p q))) (fun _ => Iff.rfl)
      (fun H => etaMap (iotaQ D) H)).symm.trans (sum_etaMap_eq (iotaQ_injective D))
  have e2 : ∑ H : Hyp (ZMod q) (UQ p (kF p q)), etaComap (piQ D) H.1 =
      epsIdem (piQ D).ker - epsIdem ⊤ :=
    (Finset.sum_subtype (hyperplanes (ZMod q) (UQ p (kF p q))) (fun _ => Iff.rfl)
      (fun H => etaComap (piQ D) H)).symm.trans (sum_etaComap_eq (piQ_surjective D))
  rw [ker_piQ] at e2
  calc ∑ ω : Om D, etaQ D ω = ∑ H : Hyp (ZMod q) (MQ p (kF p q)), etaMap (iotaQ D) H.1 +
        ∑ H : Hyp (ZMod q) (UQ p (kF p q)), etaComap (piQ D) H.1 := Fintype.sum_sum_type _
    _ = _ := by rw [e1, e2, sub_add_sub_cancel]

omit [Fact (p ≠ 2)] in
theorem range_iotaQ_le_center : (iotaQ D).range ≤ Subgroup.center (Q D) := by
  rintro _ ⟨y, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  show x * (⟨0, Multiplicative.toAdd y⟩ : Q D) = ⟨0, Multiplicative.toAdd y⟩ * x
  refine Heis.ext ?_ ?_
  · simp
  · simp [add_comm]

theorem etaQ_central (ω : Om D) (y : MonoidAlgebra ℚ (Q D)) :
    etaQ D ω * y = y * etaQ D ω := by
  rcases ω with H | H
  · show etaMap (iotaQ D) H.1 * y = y * etaMap (iotaQ D) H.1
    rw [etaMap, sub_mul, mul_sub, epsMap_central_of_le_center _ (range_iotaQ_le_center D),
      epsIdem_central_of_center _ (range_iotaQ_le_center D)]
  · show etaComap (piQ D) H.1 * y = y * etaComap (piQ D) H.1
    rw [etaComap, sub_mul, mul_sub, epsComap_central (piQ D) H.1 y,
      epsIdem_central (⊤ : Subgroup (Q D)) y]

theorem not_dvd_card_Q (hpq : p ≠ q) : ¬ p ∣ Nat.card (Q D) := by
  rw [card_Q D (card_kF hpq)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 (hp.out.dvd_of_dvd_pow h))

theorem etaQ_integral (ω : Om D) : Nat.card (Q D) • etaQ D ω ∈
    Submodule.span ℤ (Set.range (MonoidAlgebra.of ℚ (Q D))) := by
  rcases ω with H | H
  · show Nat.card (Q D) • (epsIdem _ - epsIdem _) ∈ _
    rw [smul_sub]
    exact sub_mem (card_smul_epsIdem_mem _) (card_smul_epsIdem_mem _)
  · show Nat.card (Q D) • (epsIdem _ - epsIdem _) ∈ _
    rw [smul_sub]
    exact sub_mem (card_smul_epsIdem_mem _) (card_smul_epsIdem_mem _)

theorem mapDomain_etaQ (g : Pbar p) (ω : Om D) :
    MonoidAlgebra.mapDomain (actQ D g) (etaQ D ω) = etaQ D (g • ω) := by
  rcases ω with H | H
  · exact mapDomain_actQ_etaMap D g H.1
  · exact mapDomain_actQ_etaComap D g H.1

/-- **Stabilizers**: if `g ∈ P̄` fixes `η_ω`, then `ψ̄(g) = 0`. -/
theorem stabilizer_le_ker (h : QHyp p q) (hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p)) (ω : Om D) :
    MulAction.stabilizer (Pbar p) ω ≤ (psiBar p).ker := by
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  by_contra hψ
  have hn : ¬ p ∣ (Multiplicative.toAdd (piBar p g)).val := by
    intro hdvd
    apply hψ
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    rw [toAdd_psiBar, (ZMod.natCast_eq_zero_iff _ _).2 hdvd]
    rfl
  have hpow := pow_tauP_eq g
  rcases ω with H | H
  · have hg' : hypSMul (rhoMq D) g H = H := Sum.inl_injective hg
    have hfix := hypSMul_pow_of_fixed (rhoMq D) hg' (p ^ tauP p)
    have hc : ∀ v ∈ H.1, (D.ζ ^ 2) ^ ((Multiplicative.toAdd (piBar p g)).val * p ^ tauP p) • v ∈
        H.1 := by
      intro v hv
      have := mem_of_hypSMul_fixed (rhoMq D) hfix hv
      rwa [rhoMq_apply, hpow, rhoM_a_pow] at this
    obtain ⟨d, hd⟩ := (mem_hyperplanes.1 H.2).mem_range_algebraMap_of_smul_mem hc
    have h2 : IsPrimitiveRoot (D.ζ ^ 2) (p ^ gammaP p) :=
      hζ.pow_of_coprime 2 (Nat.Coprime.pow_right _
        ((Nat.coprime_primes Nat.prime_two hp.out).2 (Fact.out : p ≠ 2).symm))
    exact not_mem_of_order h (isPrimitiveRoot_pow_tauP h2 hn) d hd.symm
  · have hg' : hypSMul (rhoUq D) g H = H := Sum.inr_injective hg
    have hfix := hypSMul_pow_of_fixed (rhoUq D) hg' (p ^ tauP p)
    have hc : ∀ v ∈ H.1, D.ζ ^ ((Multiplicative.toAdd (piBar p g)).val * p ^ tauP p) • v ∈
        H.1 := by
      intro v hv
      have := mem_of_hypSMul_fixed (rhoUq D) hfix hv
      rwa [rhoUq_apply, hpow, rhoU_a_pow] at this
    obtain ⟨d, hd⟩ := (mem_hyperplanes.1 H.2).mem_range_algebraMap_of_smul_mem hc
    exact not_mem_of_order h (isPrimitiveRoot_pow_tauP hζ hn) d hd.symm

variable (h : QHyp p q) (hζ : IsPrimitiveRoot D.ζ (p ^ gammaP p))

/-- The grading `ℓ` of the `η_ω` (Lemma 4.2(a)): `ℓ(g⁻¹ • ω) = ℓ(ω) + ψ̄(g)`. -/
def ellQ : Om D → ZMod p :=
  (exists_orbit_grading_inv (psiBar p) (stabilizer_le_ker D h hζ)).choose

theorem ellQ_spec (g : Pbar p) (ω : Om D) :
    ellQ D h hζ (g⁻¹ • ω) = ellQ D h hζ ω + Multiplicative.toAdd (psiBar p g) :=
  (exists_orbit_grading_inv (psiBar p) (stabilizer_le_ker D h hζ)).choose_spec g ω

/-- `E_k = Σ_{ℓ(ω) = k} η_ω`. -/
def EQ (k : ZMod p) : MonoidAlgebra ℚ (Q D) :=
  ∑ ω ∈ Finset.univ.filter (fun ω => ellQ D h hζ ω = k), etaQ D ω

theorem mul_EQ (i j : ZMod p) :
    EQ D h hζ i * EQ D h hζ j = if i = j then EQ D h hζ i else 0 := by
  unfold EQ
  split_ifs with hij
  · subst hij
    exact sum_mul_self_of_orth _ (etaQ_idem D) (etaQ_orth D) _
  · exact sum_mul_sum_of_orth _ (etaQ_idem D) (etaQ_orth D) _ _
      (Finset.disjoint_filter.2 fun ω _ h1 h2 => hij (h1.symm.trans h2))

theorem sum_EQ : ∑ k, EQ D h hζ k = 1 - epsIdem (⊤ : Subgroup (Q D)) := by
  unfold EQ
  rw [Finset.sum_fiberwise]
  exact sum_etaQ D

theorem central_EQ (k : ZMod p) (y : MonoidAlgebra ℚ (Q D)) :
    EQ D h hζ k * y = y * EQ D h hζ k := by
  unfold EQ
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => etaQ_central D ω y

theorem act_EQ (g : Pbar p) (k : ZMod p) :
    MonoidAlgebra.mapDomain (actQ D g) (EQ D h hζ k) =
      EQ D h hζ (k - Multiplicative.toAdd (psiBar p g)) := by
  have e : MonoidAlgebra.mapDomain (actQ D g) (EQ D h hζ k) =
      mapDomainAlgHom ℚ ℚ (actQ D g).toMonoidHom (EQ D h hζ k) := rfl
  rw [e, EQ, map_sum]
  simp_rw [mapDomainAlgHom_apply, MulEquiv.coe_toMonoidHom, mapDomain_etaQ]
  rw [EQ, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_
  have hℓ : ellQ D h hζ ω = ellQ D h hζ (g • ω) + Multiplicative.toAdd (psiBar p g) := by
    rw [← ellQ_spec D h hζ g (g • ω), inv_smul_smul]
  rw [MulAction.toPerm_apply]
  simp only [hℓ, eq_sub_iff_add_eq]

theorem integral_EQ (k : ZMod p) : ∃ c : ℕ, ¬ p ∣ c ∧
    c • EQ D h hζ k ∈ Submodule.span ℤ (Set.range (MonoidAlgebra.of ℚ (Q D))) := by
  refine ⟨Nat.card (Q D), not_dvd_card_Q D h.ne, ?_⟩
  rw [EQ, Finset.smul_sum]
  exact Submodule.sum_mem _ fun ω _ => etaQ_integral D ω

/-- **(Q2′) for `Q(D)`**: the data `E_k` (paper, Lemma 6.5(c)). -/
def q2Data : Q2Data p (actQ D) where
  E := EQ D h hζ
  mul_E := mul_EQ D h hζ
  sum_E := sum_EQ D h hζ
  central_E := central_EQ D h hζ
  act_E := act_EQ D h hζ
  integral_E := integral_EQ D h hζ

end Idem

/-- **(Q2′)** for the explicit `Q = Q(ζ, φ_η, Φ₀)` of Theorem 7.7. -/
def q2Data_Deta (h : QHyp p q) : Q2Data p (actQ (Adm.Deta h.ne h.odd)) :=
  q2Data _ h (Adm.Deta_zeta_prim h.ne h.odd)

end OddIso

end
