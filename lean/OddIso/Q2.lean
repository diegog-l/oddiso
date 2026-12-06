module

public import OddIso.GroupP
public import OddIso.Eps

@[expose] public section

/-!
# `ψ`, `P₁` and the hypothesis (Q2′) of Theorem B

* `psiP : P → 𝔽_p`, the exponent of `a` modulo `p` (`ψ(a) = 1`, `ψ(Ã) = ψ(s) = ψ(t) = 0`),
  `P1 = ker ψ`, and `psiBar` on `P̄`.
* `Q2Data act`: the idempotents `E_0, …, E_{p-1}` of `ℚQ` used to build `θ` (paper,
  Subsection 4.2, equation (3), `eq:E`). The paper takes `E_k` to be the sum of the primitive
  central idempotents `≠ ε_Q` of grade `k`; any family with the properties below works for the proof of Theorem B
  (`ThmB.lean`). For the explicit `Q` they are built from hyperplane idempotents
  (`IdemE.lean`).

The action of `x ∈ P` on `ℚQ` is conjugation `y ↦ x⁻¹ y x` in `ℚX`; on `Q ≤ X = Q ⋊ P` it is
`q ↦ act(x̄)⁻¹ q`. The rule `x⁻¹ E_k x = E_{k + ψ(x)}` is therefore stated as
`mapDomain (act g) (E k) = E (k - ψ̄ g)` for `g ∈ P̄`. It only involves `ψ̄`, which `σ`
preserves, so the same data serve for the twisted actions `act ∘ σ^j`.
-/

noncomputable section

namespace OddIso

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-- `ψ : P → 𝔽_p`, the exponent of `a` reduced mod `p`. -/
def psiP : P p →* Multiplicative (ZMod p) :=
  (AddMonoidHom.toMultiplicative
      ((ZMod.castHom (dvd_pow_self p (gammaP_pos p).ne') (ZMod p)).toAddMonoidHom.comp
        (AddMonoidHom.fst (ZMod (p ^ gammaP p)) (ZMod p × ZMod (p ^ tauP p))))).comp
    SemidirectProduct.rightHom

theorem psiP_apply (x : P p) :
    Multiplicative.toAdd (psiP p x) =
      ZMod.castHom (dvd_pow_self p (gammaP_pos p).ne') (ZMod p)
        (Multiplicative.toAdd x.right).1 := rfl

/-- `P₁ = ker ψ = Ã⟨a^p, s, t⟩`. -/
def P1 : Subgroup (P p) := (psiP p).ker

theorem N_le_ker_psiP : N p ≤ (psiP p).ker := by
  intro x hx
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  rw [psiP_apply, ((mem_N p).mp hx).2.1, map_zero]
  rfl

/-- `ψ` on `P̄`. -/
def psiBar : Pbar p →* Multiplicative (ZMod p) :=
  QuotientGroup.lift (N p) (psiP p) (N_le_ker_psiP p)

theorem psiBar_mk (x : P p) : psiBar p (x : Pbar p) = psiP p x := rfl

variable {Qg : Type} [Group Qg] [Finite Qg]

/-- Hypothesis (Q2′) of Theorem B, for an action `act` of `P̄` on `Q`: idempotents
`E_0, …, E_{p-1}` of `ℚQ` that are central in `ℚQ`, pairwise orthogonal with sum `1 - ε_Q`,
`p`-integral, and permuted by `P` according to `ψ`. -/
structure Q2Data (act : Pbar p →* MulAut Qg) where
  /-- the idempotents `E_k` -/
  E : ZMod p → MonoidAlgebra ℚ Qg
  mul_E : ∀ i j, E i * E j = if i = j then E i else 0
  sum_E : ∑ k, E k = 1 - epsIdem (⊤ : Subgroup Qg)
  central_E : ∀ k (y : MonoidAlgebra ℚ Qg), E k * y = y * E k
  /-- `x⁻¹ E_k x = E_{k + ψ(x)}`, i.e. `act(g)` maps `E_k` to `E_{k - ψ̄(g)}` -/
  act_E : ∀ (g : Pbar p) k,
    MonoidAlgebra.mapDomain (act g) (E k) = E (k - Multiplicative.toAdd (psiBar p g))
  /-- `E_k ∈ ℤ_(p) Q` -/
  integral_E : ∀ k, ∃ c : ℕ, ¬ p ∣ c ∧
    c • E k ∈ Submodule.span ℤ (Set.range (MonoidAlgebra.of ℚ Qg))

end OddIso

end
