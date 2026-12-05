module

public import OddIso.Glob.Global
public import OddIso.Adm.Final
public import OddIso.Semi.LemQc

@[expose] public section

/-!
# The main theorems

* `main_theorem_family`: the paper's Theorem (`thm:main`), for every odd prime `p` and every
  prime `q ≡ -1 (mod p^β)`. `X = Q(D₀) ⋊ P` and `Y = Q(D₀) ⋊_σ P` (`XG`, `YG`) for the explicit
  parameters `D₀` over `𝔽_{q²}` (`Adm.D0`): orders from `card_Q`, `card_XG`, `card_YG`,
  `card_P'`; `X ≇ Y` from Theorems 4.9 and 5.8 (`Adm.noniso_D0`); `ℤX ≅ ℤY` from Theorem 7.3
  (`Glob.thm_global`) with Lemma 4.5(c) (`Semi.lemQc_D`) and `Q` of exponent `q`.
* `main_theorem_three`: the case `p = 3`, derived from `main_theorem_family`.
* `main_theorem_infinite`: infinitely many `q` for each odd `p`, derived from
  `main_theorem_family` and Mathlib's Dirichlet theorem
  (`Nat.infinite_setOfPred_prime_and_eq_mod`).

The statements are those of `Challenge.lean` (agreed with D on 2026-12-03).
-/

namespace OddIso

/-- The paper's Theorem (`thm:main`). -/
theorem main_theorem_family (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ^ (if p = 3 then 3 else 2) ∣ q + 1) :
    ∃ (X Y : Type) (_ : Group X) (_ : Group Y),
      Nat.card X = p ^ (if p = 3 then 16 else 14) * q ^ (2 * p + 6 * p ^ 2) ∧
      Nat.card Y = p ^ (if p = 3 then 16 else 14) * q ^ (2 * p + 6 * p ^ 2) ∧
      IsEmpty (X ≃* Y) ∧
      Nonempty (MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ Y) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p ≠ 2) := ⟨hp2⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpq' : p ^ gammaP p ∣ q + 1 := hpq
  have hQ : Nat.card (Q (Adm.D0 hpq')) = q ^ (2 * p + 6 * p ^ 2) := card_Q _ (card_kF q)
  refine ⟨XG p (actQ (Adm.D0 hpq')), YG p (actQ (Adm.D0 hpq')), inferInstance, inferInstance,
    ?_, ?_, Adm.noniso_D0 hpq', ?_⟩
  · rw [card_XG, hQ, ← card_P, card_P', mul_comm]
  · rw [card_YG, hQ, ← card_P, card_P', mul_comm]
  · exact Glob.thm_global (Semi.lemQc_D hpq' _ (Adm.D0_zeta_prim hpq')) hQ hpq'
      (fun x => pow_char_Q (Adm.D0 hpq') x)

/-- The case `p = 3`: every prime `q ≡ -1 (mod 27)`. -/
theorem main_theorem_three (q : ℕ) (hq : q.Prime) (hq27 : 27 ∣ q + 1) :
    ∃ (X Y : Type) (_ : Group X) (_ : Group Y),
      Nat.card X = 3 ^ 16 * q ^ 60 ∧
      Nat.card Y = 3 ^ 16 * q ^ 60 ∧
      IsEmpty (X ≃* Y) ∧
      Nonempty (MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ Y) := by
  have h := main_theorem_family 3 q Nat.prime_three (by decide) hq (by simpa using hq27)
  simpa using h

/-- For every odd prime `p` there are infinitely many primes `q` with counterexamples of
order `p^a q^b`. -/
theorem main_theorem_infinite (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    {q : ℕ | q.Prime ∧ ∃ (a b : ℕ) (X Y : Type) (_ : Group X) (_ : Group Y),
      Nat.card X = p ^ a * q ^ b ∧
      Nat.card Y = p ^ a * q ^ b ∧
      IsEmpty (X ≃* Y) ∧
      Nonempty (MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ Y)}.Infinite := by
  set m := p ^ (if p = 3 then 3 else 2) with hm_def
  have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hD := Nat.infinite_setOfPred_prime_and_eq_mod (q := m) (a := -1) isUnit_one.neg
  refine hD.mono ?_
  rintro q ⟨hq, hqm⟩
  have hdvd : m ∣ q + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hqm]
    ring
  exact ⟨hq, _, _, main_theorem_family p q hp hp2 hq hdvd⟩

end OddIso
