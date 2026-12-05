module

public import Mathlib
public import OddIso.Eps

@[expose] public section

/-!
# Lemma 4.2(a) of the paper: distributing an orbit over the values of a homomorphism

Let a group `H` act on a type `Ω`, and let `λ : H → A` be a homomorphism into an additive
abelian group (in the paper `A = ℤ/p`), written as `H →* Multiplicative A`. If every stabilizer
lies in `ker λ`, there is a map `ℓ : Ω → A` with `ℓ (h • ω) = ℓ ω + λ h`
(`exists_orbit_grading`). Proof: choose a representative in each orbit.

The paper uses right actions (`ℓ(ω g) = ℓ(ω) + λ(g)`, e.g. for conjugation `ε ↦ x⁻¹ ε x`); the
variant `exists_orbit_grading_inv` gives `ℓ (h⁻¹ • ω) = ℓ ω + λ h` for a left action, which is
the same statement for the right action `ω ↦ h⁻¹ • ω`.

Neither `H` nor `Ω` needs to be finite.
-/

namespace OddIso

section Grading

variable {H Ω A : Type*} [Group H] [MulAction H Ω] [AddCommGroup A]

/-- Elements of `H` that map the same point to the same point have the same `λ`-value. -/
theorem toAdd_eq_of_smul_eq (lam : H →* Multiplicative A)
    (hstab : ∀ ω : Ω, MulAction.stabilizer H ω ≤ lam.ker) {g g' : H} {x : Ω}
    (h : g • x = g' • x) : (lam g).toAdd = (lam g').toAdd := by
  have hmem : g'⁻¹ * g ∈ MulAction.stabilizer H x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  have h1 : lam (g'⁻¹ * g) = 1 := hstab x hmem
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [h1]

/-- **Lemma 4.2(a)** (left actions). If every stabilizer lies in `ker λ`, there is
`ℓ : Ω → A` with `ℓ (h • ω) = ℓ ω + λ h`. -/
theorem exists_orbit_grading (lam : H →* Multiplicative A)
    (hstab : ∀ ω : Ω, MulAction.stabilizer H ω ≤ lam.ker) :
    ∃ ℓ : Ω → A, ∀ (h : H) (ω : Ω), ℓ (h • ω) = ℓ ω + (lam h).toAdd := by
  classical
  -- a representative of the orbit of `ω`
  let rep : Ω → Ω := fun ω => (Quotient.mk (MulAction.orbitRel H Ω) ω).out
  have hrep : ∀ ω, ∃ g : H, g • rep ω = ω := by
    intro ω
    have h1 : rep ω ∈ MulAction.orbit H ω :=
      (MulAction.orbitRel_apply).1 (Quotient.mk_out (s := MulAction.orbitRel H Ω) ω)
    obtain ⟨g, hg⟩ := h1
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  have hrep_smul : ∀ (h : H) ω, rep (h • ω) = rep ω := by
    intro h ω
    simp only [rep]
    congr 1
    exact Quotient.sound ((MulAction.orbitRel_apply).2 ⟨h, rfl⟩)
  refine ⟨fun ω => (lam (hrep ω).choose).toAdd, fun h ω => ?_⟩
  have h1 : (hrep (h • ω)).choose • rep ω = h • ω :=
    (congrArg (fun x => (hrep (h • ω)).choose • x) (hrep_smul h ω)).symm.trans
      (hrep (h • ω)).choose_spec
  have h0 := (hrep ω).choose_spec
  have h2 : (hrep (h • ω)).choose • rep ω = (h * (hrep ω).choose) • rep ω := by
    rw [h1, mul_smul, h0]
  show (lam (hrep (h • ω)).choose).toAdd = (lam (hrep ω).choose).toAdd + (lam h).toAdd
  rw [toAdd_eq_of_smul_eq lam hstab h2, map_mul, toAdd_mul, add_comm]

/-- **Lemma 4.2(a)** for the right action `ω ↦ h⁻¹ • ω` (as in the paper, e.g. conjugation
`ε ↦ x⁻¹ ε x`): there is `ℓ : Ω → A` with `ℓ (h⁻¹ • ω) = ℓ ω + λ h`. -/
theorem exists_orbit_grading_inv (lam : H →* Multiplicative A)
    (hstab : ∀ ω : Ω, MulAction.stabilizer H ω ≤ lam.ker) :
    ∃ ℓ : Ω → A, ∀ (h : H) (ω : Ω), ℓ (h⁻¹ • ω) = ℓ ω + (lam h).toAdd := by
  obtain ⟨ℓ, hℓ⟩ := exists_orbit_grading lam hstab
  refine ⟨fun ω => -ℓ ω, fun h ω => ?_⟩
  simp only [hℓ, map_inv, toAdd_inv]
  abel

end Grading

end OddIso

end
