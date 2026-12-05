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

end OddIso

end
