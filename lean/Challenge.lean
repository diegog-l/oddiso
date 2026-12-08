module

public import Mathlib

public section

/-!
# Challenge: Theorem A of the paper

Paper: *Infinite families of odd-order groups with isomorphic integral group rings*
(`odd_iso_family.tex` at the root of this repository), Theorem A:

> Let `p` and `q` be distinct odd primes. Put `e = 2` if `p = 3` and `e = 1` if `p ≥ 5`, put
> `γ = e + 1 + val_p(q - 1)`, and let `f` be the multiplicative order of `q` modulo `p^γ`.
> Then there are `p` pairwise non-isomorphic, directly indecomposable groups of order
> `p^(11 + e + γ) · q^(f (p + 3p²))` whose integral group rings are isomorphic.

This file is the whole statement to audit. It imports only Mathlib and introduces no new
definitions. The proofs are in `OddIso/` and are restated with these exact types in
`Solution.lean`.

Besides Theorem A, the file states its consequence for two groups of order `p^a q^b`, the
instance `(p, q) = (3, 53)`, and the minimality of that instance (Remark 8.4 of the paper).

How the statement is modelled:
* the integral group ring `ℤG` is Mathlib's `MonoidAlgebra ℤ G`, and `ℤG ≅ ℤH` is a ring
  isomorphism `≃+*` (over `ℤ` the same as a `ℤ`-algebra isomorphism);
* `G ≇ H` is `IsEmpty (G ≃* H)`: there is no group isomorphism;
* "of order `n`" is `Nat.card G = n`; since `n ≠ 0`, this forces `G` to be finite;
* `G` is *directly indecomposable* if it is non-trivial (here implied by the order) and
  whenever `G ≅ H × K` one of `H`, `K` is trivial (`Subsingleton`);
* `val_p` is `padicValNat p`, and the multiplicative order of `q` modulo `p^γ` is
  `orderOf (q : ZMod (p ^ γ))` (`q` is a unit modulo `p^γ`, as `p ≠ q`);
* `e`, `γ` and `f` are given as variables together with their defining equations.
-/

/-- **Theorem A.** For distinct odd primes `p` and `q`, with `e`, `γ`, `f` as in the paper,
there are `p` pairwise non-isomorphic, directly indecomposable groups `G 0, …, G (p-1)` of order
`p^(11 + e + γ) · q^(f (p + 3p²))` whose integral group rings are all isomorphic. -/
theorem OddIso.theorem_A (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (e γ f : ℕ) (he : e = if p = 3 then 2 else 1)
    (hγ : γ = e + 1 + padicValNat p (q - 1)) (hf : f = orderOf (q : ZMod (p ^ γ))) :
    ∃ (G : Fin p → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2))) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ (i : Fin p) (H K : Type) [Group H] [Group K],
        Nonempty (G i ≃* H × K) → Subsingleton H ∨ Subsingleton K) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) := by
  sorry

/-- **Odd-order counterexamples for every pair of distinct odd primes.** For distinct odd
primes `p` and `q` there are non-isomorphic groups `X` and `Y` of order `p^a q^b` with
isomorphic integral group rings. -/
theorem OddIso.odd_order_counterexample (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∃ (a b : ℕ) (X Y : Type) (_ : Group X) (_ : Group Y),
      Nat.card X = p ^ a * q ^ b ∧ Nat.card Y = p ^ a * q ^ b ∧
      IsEmpty (X ≃* Y) ∧ Nonempty (MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ Y) := by
  sorry

/-- **The smallest example of the construction** (`(p, q) = (3, 53)`, introduction of the
paper): three pairwise non-isomorphic, directly indecomposable groups of order
`3^16 · 53^60` with isomorphic integral group rings. -/
theorem OddIso.example_3_53 :
    ∃ (G : Fin 3 → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = 3 ^ 16 * 53 ^ 60) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ (i : Fin 3) (H K : Type) [Group H] [Group K],
        Nonempty (G i ≃* H × K) → Subsingleton H ∨ Subsingleton K) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) := by
  sorry

/-- **Minimality of the example `(3, 53)`** (Remark 8.4 of the paper): for distinct odd primes
`p`, `q`, with `e`, `γ`, `f` as in Theorem A, the order `p^(11 + e + γ) · q^(f (p + 3p²))` of the
groups of Theorem A is at least `3^16 · 53^60`, with equality exactly for `(p, q) = (3, 53)`. -/
theorem OddIso.example_3_53_minimal (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (e γ f : ℕ) (he : e = if p = 3 then 2 else 1)
    (hγ : γ = e + 1 + padicValNat p (q - 1)) (hf : f = orderOf (q : ZMod (p ^ γ))) :
    3 ^ 16 * 53 ^ 60 ≤ p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2)) ∧
      (p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2)) = 3 ^ 16 * 53 ^ 60 ↔ p = 3 ∧ q = 53) := by
  sorry
