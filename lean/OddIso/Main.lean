module

public import OddIso.PBases
public import OddIso.Indecomp
public import OddIso.GroupPF

@[expose] public section

/-!
# Theorem A

* `theorem_A_of`: Theorem A for `γ` given as a `GammaP` instance, `q` with `QHyp p q`, and
  Step 3 of Prop. 8.2 as a hypothesis. The groups are `Y_i = Q ⋊_{σ^i} P` for `i < p`,
  with `Q = Q(ζ, φ_η, Φ₀)` over `k = 𝔽_{q^f}` (`Adm.Deta`):
  * order: `card_XG`, `Adm.card_Q_Deta`;
  * `Y_i ≇ Y_j` and `ℤY_i ≅ ℤY_j`: Theorem 8.1 (`group_bases_of`), with (Q2′) for this `Q`
    (`q2Data_Deta`), Theorem 7.7 (`Adm.admissible_Deta`) and faithfulness (`actQ_injective`);
  * direct indecomposability: Prop. 8.2 (`Indecomp.indecomposable`) with `τ = σ^i`.
* `theorem_A`: the statement of `Challenge.lean`. It installs `γ = e + 1 + val_p(q - 1)`,
  checks `QHyp p q` (`p^(γ - e) = p^(val_p(q-1) + 1) ∤ q - 1`) and uses `noFactorInN`.
* `odd_order_counterexample`, `example_3_53`: consequences of `theorem_A`.
-/

noncomputable section

namespace OddIso

namespace Main

/-- Theorem A for an installed `γ` and `q` with `QHyp p q`, given Step 3 of Prop. 8.2. -/
theorem theorem_A_of (p q : ℕ) [Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] [Fact q.Prime]
    (h : QHyp p q) (hP3 : Indecomp.NoFactorInN p) :
    ∃ (G : Fin p → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) =
        p ^ (11 + tauP p + gammaP p) * q ^ (fOrd p q * (p + 3 * p ^ 2))) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ (i : Fin p) (H K : Type) [Group H] [Group K],
        Nonempty (G i ≃* H × K) → Subsingleton H ∨ Subsingleton K) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) := by
  have hQ : Nat.card (Q (Adm.Deta h.ne h.odd)) = q ^ (fOrd p q * (p + 3 * p ^ 2)) :=
    Adm.card_Q_Deta h.ne h.odd
  obtain ⟨hni, hring⟩ := group_bases_of (q2Data_Deta h) hQ h.ne
    (actQ_injective (Adm.Deta h.ne h.odd) (Adm.Deta_zeta_prim h.ne h.odd))
    (Adm.admissible_Deta h.ne h.odd)
  refine ⟨fun i => XG p (actPow (actQ (Adm.Deta h.ne h.odd)) i), fun _ => inferInstance,
    fun i => ?_, hni, fun i H K _ _ ⟨e⟩ => ?_, hring⟩
  · rw [card_XG, hQ, mul_comm]
  · exact Indecomp.indecomposable (D := Adm.Deta h.ne h.odd) (τ := sigmaBar p ^ (i : ℕ)) h.ne
      rfl (Adm.Deta_phi_ne h.ne h.odd) (Adm.Deta_Phi_ne h.ne h.odd) hP3 e

/-- **Theorem A** (the statement of `Challenge.lean`). -/
theorem theorem_A (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (e γ f : ℕ) (he : e = if p = 3 then 2 else 1)
    (hγ : γ = e + 1 + padicValNat p (q - 1)) (hf : f = orderOf (q : ZMod (p ^ γ))) :
    ∃ (G : Fin p → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = p ^ (11 + e + γ) * q ^ (f * (p + 3 * p ^ 2))) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ (i : Fin p) (H K : Type) [Group H] [Group K],
        Nonempty (G i ≃* H × K) → Subsingleton H ∨ Subsingleton K) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p ≠ 2) := ⟨hp2⟩
  have : Fact q.Prime := ⟨hq⟩
  have heτ : tauP p = e := by rw [he]; rfl
  let : GammaP p := ⟨γ, by rw [heτ, hγ]; omega⟩
  have hγ' : gammaP p = γ := rfl
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hQH : QHyp p q := ⟨hpq, hq2, by
    rw [hγ', heτ, hγ, show e + 1 + padicValNat p (q - 1) - e = padicValNat p (q - 1) + 1 by omega,
      Nat.padicValNat_def]
    exact pow_succ_multiplicity_not_dvd hq1⟩
  obtain ⟨G, hG, hcard, hni, hind, hring⟩ :=
    theorem_A_of p q hQH (fun ρ₁ ρ₂ h₁ h₂ h₃ h₄ => noFactorInN ρ₁ ρ₂ h₁ h₂ h₃ h₄)
  refine ⟨G, hG, fun i => ?_, hni, hind, hring⟩
  rw [hcard i, heτ, hγ', hf]
  rfl

/-- **Odd-order counterexamples for every pair of distinct odd primes** (from `theorem_A`
with `G 0` and `G 1`). -/
theorem odd_order_counterexample (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∃ (a b : ℕ) (X Y : Type) (_ : Group X) (_ : Group Y),
      Nat.card X = p ^ a * q ^ b ∧ Nat.card Y = p ^ a * q ^ b ∧
      IsEmpty (X ≃* Y) ∧ Nonempty (MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ Y) := by
  obtain ⟨G, hG, hcard, hni, -, hring⟩ :=
    theorem_A p q hp hq hp2 hq2 hpq _ _ _ rfl rfl rfl
  have h1 : 1 < p := hp.one_lt
  refine ⟨_, _, G ⟨0, hp.pos⟩, G ⟨1, h1⟩, hG _, hG _, hcard _, hcard _, hni _ _ ?_, hring _ _⟩
  simp [Fin.ext_iff]

/-- **The smallest example** `(p, q) = (3, 53)`: `e = 2`, `γ = 3`, `f = 2`. -/
theorem example_3_53 :
    ∃ (G : Fin 3 → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = 3 ^ 16 * 53 ^ 60) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ (i : Fin 3) (H K : Type) [Group H] [Group K],
        Nonempty (G i ≃* H × K) → Subsingleton H ∨ Subsingleton K) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) := by
  have hv : padicValNat 3 (53 - 1) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by norm_num)
  have hf : orderOf ((53 : ℕ) : ZMod (3 ^ 3)) = 2 := orderOf_eq_prime (by decide) (by decide)
  obtain ⟨G, hG, hcard, hni, hind, hring⟩ :=
    theorem_A 3 53 Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 3 2
      (by simp) (by rw [hv]) hf.symm
  refine ⟨G, hG, fun i => ?_, hni, hind, hring⟩
  rw [hcard i]
  norm_num

end Main

end OddIso

end
