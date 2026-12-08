module

public import OddIso

public section

/-!
# Solution

The statements of `Challenge.lean`, word for word, proved by the corresponding theorems of
`OddIso/Main.lean` (namespace `OddIso.Main`).
-/

theorem OddIso.theorem_A (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (e γ f : ℕ) (he : e = if p = 3 then 2 else 1)
    (hγ : γ = e + 1 + padicValNat p (q - 1)) (hf : f = orderOf (q : ZMod (p ^ γ))) :
    ∃ (G : Fin p → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2))) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ (i : Fin p) (H K : Type) [Group H] [Group K],
        Nonempty (G i ≃* H × K) → Subsingleton H ∨ Subsingleton K) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) :=
  OddIso.Main.theorem_A p q hp hq hp2 hq2 hpq e γ f he hγ hf

theorem OddIso.odd_order_counterexample (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∃ (a b : ℕ) (X Y : Type) (_ : Group X) (_ : Group Y),
      Nat.card X = p ^ a * q ^ b ∧ Nat.card Y = p ^ a * q ^ b ∧
      IsEmpty (X ≃* Y) ∧ Nonempty (MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ Y) :=
  OddIso.Main.odd_order_counterexample p q hp hq hp2 hq2 hpq

theorem OddIso.example_3_53 :
    ∃ (G : Fin 3 → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = 3 ^ 16 * 53 ^ 60) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ (i : Fin 3) (H K : Type) [Group H] [Group K],
        Nonempty (G i ≃* H × K) → Subsingleton H ∨ Subsingleton K) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) :=
  OddIso.Main.example_3_53

theorem OddIso.example_3_53_minimal (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (e γ f : ℕ) (he : e = if p = 3 then 2 else 1)
    (hγ : γ = e + 1 + padicValNat p (q - 1)) (hf : f = orderOf (q : ZMod (p ^ γ))) :
    3 ^ 16 * 53 ^ 60 ≤ p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2)) ∧
      (p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2)) = 3 ^ 16 * 53 ^ 60 ↔ p = 3 ∧ q = 53) :=
  OddIso.Minimal.example_3_53_minimal p q hp hq hp2 hq2 hpq e γ f he hγ hf
