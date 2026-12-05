module

public import OddIso.Kappa

@[expose] public section

/-!
# The data `D_i` of Lemma 4.6 (`lem:D`), as an interface

`DData act` packages idempotents `D_0, …, D_{p-1}` of `ℚX`, `X = Q ⋊ P`, with the properties
proved in Lemma 4.6 of the paper, plus the explicit formula for `D' = 1 - Σ D_i` from its proof:
`D' = ε_{Z₀}(1 - ε_Q) + ε_{Z₀} ε_Q ε_{⟨v⟩}`. They are constructed in `IdemD.lean` (for every
`Q` and every action) and used in `ThmB.lean`.

Conjugation by `x ∈ P` is written `ofX(x)⁻¹ * D * ofX(x)`.
-/

noncomputable section

namespace OddIso

namespace XY

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {Qg : Type} [Group Qg] [Finite Qg]
  (act : Pbar p →* MulAut Qg)

local notation "ofX" => MonoidAlgebra.of ℚ (XG p act)

/-- `ε_Q ∈ ℚX`. -/
def epsQX : QXG p act := epsIdem (N₁ p act)

/-- `ε_{⟨v⟩} ∈ ℚX`. -/
def epsV : QXG p act := epsIdem (Subgroup.zpowers (inP p act (v p)))

/-- Lemma 4.6: idempotents `D_i` of `ℚX`. -/
structure DData where
  /-- the idempotents `D_i` -/
  D : ZMod p → QXG p act
  mul_D : ∀ i j, D i * D j = if i = j then D i else 0
  comm_Q : ∀ i (g : Qg),
    D i * ofX (SemidirectProduct.inl g) = ofX (SemidirectProduct.inl g) * D i
  /-- `x⁻¹ D_i x = D_{i + φ(x)}` for `x ∈ P` -/
  conj_D : ∀ i (x : P p), ofX ((inP p act x)⁻¹) * D i * ofX (inP p act x) =
    D (i + Multiplicative.toAdd (phiP p x))
  /-- `1 - Σ D_i = ε_{Z₀}(1 - ε_Q) + ε_{Z₀} ε_Q ε_{⟨v⟩}` -/
  sum_D : 1 - ∑ i, D i = epsZi p act (some 0) * (1 - epsQX p act) +
    epsZi p act (some 0) * epsQX p act * epsV p act

end XY

end OddIso

end
