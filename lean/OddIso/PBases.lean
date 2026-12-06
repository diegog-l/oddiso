module

public import OddIso.ThmB
public import OddIso.IdemD
public import OddIso.IdemE

@[expose] public section

/-!
# The groups `Y_j = Q ⋊_{σ^j} P` (Theorem 8.1)

For `j : ℕ` let `Y_j = Q ⋊_{σ^j} P` (`x ∈ P` acts on `Q` as `σ^j(x̄)`; `XG p (actPow act j)`),
so `Y_0 = X` and `Y_1 = YG p act` up to unfolding.

* `ringEquiv_succ`, `ringEquiv_zero`: `ℤY_j ≅ ℤY_{j+1}` by Theorem B (`XY.thmB`) for the
  action `act ∘ σ^j`: the data `D_i` exist for every action (`XY.dData`), and (Q2′) transfers
  from `act` to `act ∘ σ^j` because `ψ̄ ∘ σ = ψ̄` (`Q2Data.comp`, `psiBar_sigmaBar_pow`). This
  replaces the paper's direct construction of `Y_j` inside `ℤ[1/p]X` for `j ≥ 2`.
* `noniso_add`: `Y_i ≇ Y_{i+m}` for `p ∤ m` (Corollary 5.3, via Proposition 5.1 with `σ^m`,
  `prop_P_e_pow`), for admissible faithful actions.
* `group_bases_of`: the two halves of Theorem 8.1 for an abstract `Q`.
-/

noncomputable section

namespace OddIso

open OddIso.XY

/-! ### Semidirect products with equal actions -/

/-- Semidirect products with equal actions are isomorphic. -/
theorem sd_mulEquiv_of_eq {Nn G : Type} [Group Nn] [Group G] {φ φ' : G →* MulAut Nn}
    (h : φ = φ') : Nonempty (SemidirectProduct Nn G φ ≃* SemidirectProduct Nn G φ') := by
  subst h; exact ⟨MulEquiv.refl _⟩

/-- Semidirect products with equal actions have isomorphic integral group rings. -/
theorem sd_ringEquiv_of_eq {Nn G : Type} [Group Nn] [Group G] {φ φ' : G →* MulAut Nn}
    (h : φ = φ') : Nonempty (MonoidAlgebra ℤ (SemidirectProduct Nn G φ) ≃+*
      MonoidAlgebra ℤ (SemidirectProduct Nn G φ')) := by
  subst h; exact ⟨RingEquiv.refl _⟩

section Sigma

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-- `σ^n x = x v̄^{n φ(x)}`. -/
theorem sigmaBar_pow_apply (n : ℕ) (x : Pbar p) :
    (sigmaBar p ^ n) x = x * vPow p (phiBar p x) ^ n := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, mul_one]; rfl
  | succ n ih =>
    rw [pow_succ (sigmaBar p) n, MulAut.mul_apply, ih]
    have h1 : sigmaBar p x = x * vPow p (phiBar p x) := rfl
    have h2 : phiBar p (sigmaBar p x) = phiBar p x := by
      rw [h1, map_mul, phiBar_vPow, mul_one]
    rw [h2, h1, mul_assoc, ← pow_succ' (vPow p (phiBar p x)) n]

/-- `σ^p = 1`. -/
theorem sigmaBar_pow_p : sigmaBar p ^ p = 1 := by
  refine MulEquiv.ext fun x => ?_
  rw [sigmaBar_pow_apply, ← map_pow, MulAut.one_apply]
  have : phiBar p x ^ p = 1 := by
    rw [← ofAdd_toAdd (phiBar p x), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero]
  rw [this, map_one, mul_one]

/-- `σ^n = σ^{n'}` when `n ≡ n' (mod p)`. -/
theorem sigmaBar_pow_modEq {n n' : ℕ} (h : n ≡ n' [MOD p]) : sigmaBar p ^ n = sigmaBar p ^ n' := by
  have key : ∀ k, sigmaBar p ^ k = sigmaBar p ^ (k % p) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, sigmaBar_pow_p, one_pow, one_mul]
  rw [key n, key n', h]

/-- `ψ(v) = 0`, so `ψ̄ ∘ v̄^{(·)} = 1`. -/
theorem psiBar_vPow (k : Multiplicative (ZMod p)) : psiBar p (vPow p k) = 1 := by
  show psiBar p ((v p : Pbar p) ^ (Multiplicative.toAdd k).val) = 1
  rw [map_pow, psiBar_mk]
  have : psiP p (v p) = 1 := by
    rw [psiP, MonoidHom.comp_apply, v, ofA, SemidirectProduct.rightHom_inl, map_one]
  rw [this, one_pow]

/-- `ψ̄ ∘ σ^n = ψ̄`. -/
theorem psiBar_sigmaBar_pow (n : ℕ) (x : Pbar p) : psiBar p ((sigmaBar p ^ n) x) = psiBar p x := by
  rw [sigmaBar_pow_apply, map_mul, map_pow, psiBar_vPow, one_pow, mul_one]

/-- Prop. 3.2(e) for powers: for `p ∤ m`, no automorphism of `P` mapping `N` onto `N`
induces `σ^m`. If `β` induced `σ^m`, then `β^{m'}` with `m m' ≡ 1 (mod p)` would induce `σ`. -/
theorem prop_P_e_pow (m : ℕ) (hm : ¬ p ∣ m) :
    ¬ ∃ β : P p ≃* P p, (N p).map β.toMonoidHom = N p ∧
      ∀ x : P p, ((β x : P p) : Pbar p) = (sigmaBar p ^ m) x := by
  rintro ⟨β, hβN, hβ⟩
  -- an inverse of `m` mod `p`
  have hu : (m : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  set m' := ((m : ZMod p)⁻¹).val
  have hmm' : m * m' ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id', id, mul_inv_cancel₀ hu]
  have hNpow : ∀ n : ℕ, (N p).map (β ^ n).toMonoidHom = N p := by
    intro n
    induction n with
    | zero =>
      ext x; simp
    | succ n ih =>
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [pow_succ β n]
        show (β ^ n) (β y) ∈ N p
        have h1 : β y ∈ (N p).map β.toMonoidHom := ⟨y, hy, rfl⟩
        rw [hβN] at h1
        have h2 : (β ^ n) (β y) ∈ (N p).map (β ^ n).toMonoidHom := ⟨β y, h1, rfl⟩
        rwa [ih] at h2
      · intro hx
        have h1 : x ∈ (N p).map (β ^ n).toMonoidHom := by rw [ih]; exact hx
        obtain ⟨y, hy, rfl⟩ := h1
        have h2 : y ∈ (N p).map β.toMonoidHom := by rw [hβN]; exact hy
        obtain ⟨z, hz, rfl⟩ := h2
        exact ⟨z, hz, by rw [pow_succ β n]; rfl⟩
  have hpow : ∀ (n : ℕ) (x : P p), (((β ^ n) x : P p) : Pbar p) = (sigmaBar p ^ (m * n)) x := by
    intro n
    induction n with
    | zero => intro x; rw [pow_zero, mul_zero, pow_zero]; rfl
    | succ n ih =>
      intro x
      rw [pow_succ β n, MulAut.mul_apply, ih, hβ, mul_add, mul_one, pow_add (sigmaBar p) (m * n) m,
        MulAut.mul_apply]
  refine prop_P_e p ⟨β ^ m', hNpow m', fun x => ?_⟩
  rw [hpow, sigmaBar_pow_modEq p hmm', pow_one]

end Sigma

/-! ### Twisting the action by an automorphism of `P̄` -/

section Twist

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {Qg : Type} [Group Qg]
  (act : Pbar p →* MulAut Qg)

/-- If `act` is admissible, so is `act ∘ τ` (`τ Ā(act ∘ τ) τ⁻¹ ⊆ Ā(act)`). -/
theorem admissible_comp (τ : Pbar p ≃* Pbar p) (hadm : Admissible p act) :
    Admissible p (act.comp τ.toMonoidHom) := by
  rintro ρ ⟨β, hβ⟩
  let T : XbarG p (act.comp τ.toMonoidHom) ≃* XbarG p act :=
    { toFun := fun x => ⟨x.left, τ x.right⟩
      invFun := fun y => ⟨y.left, τ.symm y.right⟩
      left_inv := fun x => SemidirectProduct.ext rfl (τ.symm_apply_apply x.right)
      right_inv := fun y => SemidirectProduct.ext rfl (τ.apply_symm_apply y.right)
      map_mul' := fun x y => SemidirectProduct.ext rfl (map_mul τ x.right y.right) }
  have hT : ∀ x, SemidirectProduct.rightHom (T x) = τ (SemidirectProduct.rightHom x) :=
    fun _ => rfl
  have hT' : ∀ y, SemidirectProduct.rightHom (T.symm y) = τ.symm (SemidirectProduct.rightHom y) :=
    fun _ => rfl
  have hmem : τ.symm.trans (ρ.trans τ) ∈ Abar p act := by
    refine ⟨T.symm.trans (β.trans T), fun y => ?_⟩
    simp only [MulEquiv.trans_apply]
    rw [hT, hβ, hT']
  obtain ⟨g, hg⟩ := hadm _ hmem
  refine ⟨τ.symm g, MulEquiv.ext fun x => ?_⟩
  have h := DFunLike.congr_fun hg (τ x)
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply] at h
  rw [MulAut.conj_apply, ← MulEquiv.symm_apply_apply τ (ρ x), h, map_mul, map_mul, map_inv,
    MulEquiv.symm_apply_apply]

variable [Finite Qg]

/-- (Q2′) survives twisting the action by `τ` if `ψ̄ ∘ τ = ψ̄`. -/
def Q2Data.comp {act : Pbar p →* MulAut Qg} (E : Q2Data p act) (τ : Pbar p ≃* Pbar p)
    (hτ : ∀ g, psiBar p (τ g) = psiBar p g) : Q2Data p (act.comp τ.toMonoidHom) where
  E := E.E
  mul_E := E.mul_E
  sum_E := E.sum_E
  central_E := E.central_E
  act_E g k := by
    rw [← hτ g]
    exact E.act_E (τ g) k
  integral_E := E.integral_E

end Twist

/-! ### The groups `Y_j` -/

section Bases

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {Qg : Type} [Group Qg] [Finite Qg]
  (act : Pbar p →* MulAut Qg)

/-- The action of `Y_j = Q ⋊_{σ^j} P`. -/
abbrev actPow (j : ℕ) : Pbar p →* MulAut Qg := act.comp (sigmaBar p ^ j).toMonoidHom

omit [Finite Qg] in
/-- `act ∘ σ^{j+m} = (act ∘ σ^j) ∘ σ^m`. -/
theorem actPow_add (j m : ℕ) :
    actPow act (j + m) = (actPow act j).comp (sigmaBar p ^ m).toMonoidHom := by
  refine MonoidHom.ext fun g => ?_
  simp only [actPow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pow_add, MulAut.mul_apply]

omit [Finite Qg] in
/-- `Y_{j+m} ≅ Q ⋊ P` with the action `(act ∘ σ^j) ∘ σ^m`. -/
theorem xg_actPow_add (j m : ℕ) :
    Nonempty (XG p (actPow act (j + m)) ≃*
      XG p ((actPow act j).comp (sigmaBar p ^ m).toMonoidHom)) :=
  sd_mulEquiv_of_eq (congrArg (fun φ => φ.comp (QuotientGroup.mk' (N p))) (actPow_add act j m))

variable {act}

/-- `ℤY_j ≅ ℤY_{j+1}` (Theorem B for the action twisted by `σ^j`). -/
theorem ringEquiv_succ (E : Q2Data p act) (j : ℕ) :
    Nonempty (MonoidAlgebra ℤ (XG p (actPow act j)) ≃+*
      MonoidAlgebra ℤ (XG p (actPow act (j + 1)))) := by
  obtain ⟨e₁⟩ := XY.thmB p (actPow act j)
    (Q2Data.comp p E (sigmaBar p ^ j) (psiBar_sigmaBar_pow p j))
    (XY.dData p (actPow act j))
  have h : (actPow act j).comp (sigmaBar p).toMonoidHom = actPow act (j + 1) := by
    rw [actPow_add, pow_one]
  obtain ⟨e₂⟩ := sd_ringEquiv_of_eq (congrArg (fun φ => φ.comp (QuotientGroup.mk' (N p))) h)
  exact ⟨e₁.trans e₂⟩

/-- `ℤY_0 ≅ ℤY_j` for every `j`. -/
theorem ringEquiv_zero (E : Q2Data p act) (j : ℕ) :
    Nonempty (MonoidAlgebra ℤ (XG p (actPow act 0)) ≃+*
      MonoidAlgebra ℤ (XG p (actPow act j))) := by
  induction j with
  | zero => exact ⟨RingEquiv.refl _⟩
  | succ j ih =>
    obtain ⟨e₁⟩ := ih
    obtain ⟨e₂⟩ := ringEquiv_succ E j
    exact ⟨e₁.trans e₂⟩

variable (act) in
/-- `Y_i ≇ Y_{i+m}` for `p ∤ m`, if `(P̄, Q)` is admissible and `act` faithful. -/
theorem noniso_add {q b : ℕ} [Fact q.Prime] (hQ : Nat.card Qg = q ^ b) (hpq : p ≠ q)
    (hfaith : Function.Injective act) (hadm : Admissible p act) (i m : ℕ) (hm : ¬ p ∣ m) :
    IsEmpty (XG p (actPow act i) ≃* XG p (actPow act (i + m))) := by
  have hfaith' : Function.Injective (actPow act i) := hfaith.comp (sigmaBar p ^ i).injective
  have hadm' : Admissible p (actPow act i) := admissible_comp p act (sigmaBar p ^ i) hadm
  have h := XY.thm_noniso_tau p (actPow act i) (sigmaBar p ^ m) hQ hpq hfaith' hadm'
    (prop_P_e_pow p m hm)
  obtain ⟨e⟩ := xg_actPow_add act i m
  exact ⟨fun f => h.false (f.trans e)⟩

/-- **Theorem 8.1**, ring isomorphisms and non-isomorphism, for an admissible faithful action
with (Q2′). -/
theorem group_bases_of {q b : ℕ} [Fact q.Prime] (E : Q2Data p act) (hQ : Nat.card Qg = q ^ b)
    (hpq : p ≠ q) (hfaith : Function.Injective act) (hadm : Admissible p act) :
    (∀ i j : Fin p, i ≠ j → IsEmpty (XG p (actPow act i) ≃* XG p (actPow act j))) ∧
      (∀ i j : Fin p, Nonempty (MonoidAlgebra ℤ (XG p (actPow act i)) ≃+*
        MonoidAlgebra ℤ (XG p (actPow act j)))) := by
  have hlt : ∀ i j : Fin p, (i : ℕ) < j →
      IsEmpty (XG p (actPow act i) ≃* XG p (actPow act j)) := by
    intro i j hij
    have hm : ¬ p ∣ ((j : ℕ) - i) := fun hd =>
      absurd (Nat.le_of_dvd (by omega) hd) (by have := j.2; omega)
    have h := noniso_add act hQ hpq hfaith hadm i ((j : ℕ) - i) hm
    rwa [Nat.add_sub_cancel' hij.le] at h
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
    · exact hlt i j h
    · exact ⟨fun f => (hlt j i h).false f.symm⟩
  · obtain ⟨ei⟩ := ringEquiv_zero E i
    obtain ⟨ej⟩ := ringEquiv_zero E j
    exact ⟨ei.symm.trans ej⟩

end Bases

end OddIso

end
