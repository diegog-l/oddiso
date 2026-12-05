module

public import OddIso.Adm.Steps

@[expose] public section

/-!
# M5: generators and commutators of `PM`

* `inA`, `inE` are homomorphisms; powers of the named elements;
* the commutator formula `⁅x, y⁆ = (δ_{x.e} y.a − δ_{y.e} x.a)` in `A₀`, where
  `δ_e b = e·b − b` (`commM`); `w̄₁ = ⁅t̄, w̄₀⁆`, `v̄ = ⁅s̄, w̄₀⁆`;
* `closure_gens`: `PM = ⟨ā, w̄₀, s̄, t̄⟩` (this replaces Lemma 4.1 (`lem:pres`): automorphisms
  are given by explicit formulas, and are compared on generators);
* `hom_ext_gens`, `mulEquiv_ext_gens`: homomorphisms are determined by the generators.
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

theorem inA_add (a b : ZMod p × ZMod p × ZMod p) : (inA (a + b) : PM p) = inA a * inA b :=
  PM.ext (by simp [inA]) (by simp [inA, eAct_zero]) (by simp [inA])

theorem inE_add (e e' : ZMod p × ZMod p) : (inE (e + e') : PM p) = inE e * inE e' :=
  PM.ext (by simp [inE]) (by simp [inE, eAct_map_zero]) (by simp [inE])

theorem inA_zero : (inA 0 : PM p) = 1 := rfl
theorem inE_zero : (inE 0 : PM p) = 1 := rfl

theorem inA_nsmul (k : ℕ) (a : ZMod p × ZMod p × ZMod p) : (inA (k • a) : PM p) = inA a ^ k := by
  induction k with
  | zero => simp [inA_zero]
  | succ k ih => rw [succ_nsmul, inA_add, ih, pow_succ]

theorem inE_nsmul (k : ℕ) (e : ZMod p × ZMod p) : (inE (k • e) : PM p) = inE e ^ k := by
  induction k with
  | zero => simp [inE_zero]
  | succ k ih => rw [succ_nsmul, inE_add, ih, pow_succ]

theorem aM_pow (k : ℕ) : (aM : PM p) ^ k = ⟨(k : ZMod (p ^ gammaP p)), 0, 0⟩ := by
  induction k with
  | zero => rw [pow_zero]; exact PM.ext (by simp) rfl rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine PM.ext (by simp [aM]) (by simp [aM, eAct_map_zero]) (by simp [aM])

/-- `(n, a, e) = ā^n · α · e`. -/
theorem eq_gens (x : PM p) : x = aM ^ x.n.val * inA x.a * inE x.e := by
  rw [aM_pow, ZMod.natCast_zmod_val]
  exact eq_mul x

theorem inA_eq (a : ZMod p × ZMod p × ZMod p) :
    (inA a : PM p) = w0M ^ a.1.val * w1M ^ a.2.1.val * vM ^ a.2.2.val := by
  rw [w0M, w1M, vM, ← inA_nsmul, ← inA_nsmul, ← inA_nsmul, ← inA_add, ← inA_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

theorem inE_eq (e : ZMod p × ZMod p) : (inE e : PM p) = sM ^ e.1.val * tM ^ e.2.val := by
  rw [sM, tM, ← inE_nsmul, ← inE_nsmul, ← inE_add]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- `δ_e b = e·b − b`. -/
def dlt (e : ZMod p × ZMod p) (b : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (0, e.2 * b.1, e.2 * b.2.1 + (tri p e.2 + e.1) * b.1)

omit [Fact (p ≠ 2)] in
theorem eAct_eq_add_dlt (e : ZMod p × ZMod p) (b : ZMod p × ZMod p × ZMod p) :
    eAct p e b = b + dlt e b := by
  simp only [eAct, dlt]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp; ring

theorem mul_inv_eq_inA {z w : PM p} (hn : z.n = w.n) (he : z.e = w.e) :
    z * w⁻¹ = inA (z.a - w.a) := by
  refine PM.ext (by simp [inA, hn]) ?_ (by simp [inA, he])
  simp only [mul_a, inv_a, inA, eAct_map_neg, ← eAct_add, he, add_neg_cancel, eAct_zero,
    sub_eq_add_neg]

/-- The commutator formula in `PM`. -/
theorem commM (x y : PM p) : x * y * x⁻¹ * y⁻¹ = inA (dlt x.e y.a - dlt y.e x.a) := by
  have e : x * y * x⁻¹ * y⁻¹ = (x * y) * (y * x)⁻¹ := by group
  rw [e, mul_inv_eq_inA (by simp [add_comm]) (by simp [add_comm])]
  congr 1
  simp only [mul_a, eAct_eq_add_dlt]
  abel

theorem w1M_eq : (w1M : PM p) = tM * w0M * tM⁻¹ * w0M⁻¹ := by
  rw [commM]
  simp [w1M, w0M, tM, inA, inE, dlt, tri]

theorem vM_eq : (vM : PM p) = sM * w0M * sM⁻¹ * w0M⁻¹ := by
  rw [commM]
  simp [vM, w0M, sM, inA, inE, dlt, tri]

/-- The generating set `{ā, w̄₀, s̄, t̄}`. -/
def gens : Set (PM p) := {aM, w0M, sM, tM}

theorem closure_gens : Subgroup.closure (gens : Set (PM p)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ha : aM ∈ Subgroup.closure (gens : Set (PM p)) := Subgroup.subset_closure (by simp [gens])
  have hw : w0M ∈ Subgroup.closure (gens : Set (PM p)) := Subgroup.subset_closure (by simp [gens])
  have hs : sM ∈ Subgroup.closure (gens : Set (PM p)) := Subgroup.subset_closure (by simp [gens])
  have ht : tM ∈ Subgroup.closure (gens : Set (PM p)) := Subgroup.subset_closure (by simp [gens])
  have hw1 : w1M ∈ Subgroup.closure (gens : Set (PM p)) := by
    rw [w1M_eq]
    exact mul_mem (mul_mem (mul_mem ht hw) (inv_mem ht)) (inv_mem hw)
  have hv : vM ∈ Subgroup.closure (gens : Set (PM p)) := by
    rw [vM_eq]
    exact mul_mem (mul_mem (mul_mem hs hw) (inv_mem hs)) (inv_mem hw)
  rw [eq_gens x, inA_eq, inE_eq]
  exact mul_mem (mul_mem (pow_mem ha _) (mul_mem (mul_mem (pow_mem hw _) (pow_mem hw1 _))
    (pow_mem hv _))) (mul_mem (pow_mem hs _) (pow_mem ht _))

/-- Homomorphisms out of `PM` agree if they agree on `ā, w̄₀, s̄, t̄`. -/
theorem hom_ext_gens {G : Type} [Group G] {f g : PM p →* G} (ha : f aM = g aM)
    (hw : f w0M = g w0M) (hs : f sM = g sM) (ht : f tM = g tM) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense closure_gens ?_
  intro x hx
  simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem mulEquiv_ext_gens {f g : PM p ≃* PM p} (ha : f aM = g aM)
    (hw : f w0M = g w0M) (hs : f sM = g sM) (ht : f tM = g tM) : f = g := by
  have := hom_ext_gens (f := f.toMonoidHom) (g := g.toMonoidHom) ha hw hs ht
  exact MulEquiv.ext fun x => DFunLike.congr_fun this x

end Adm

end OddIso

end
