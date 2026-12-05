module

public import OddIso.Main

@[expose] public section

/-!
# `p` pairwise non-isomorphic group bases (`thm:pbases`, `cor:pbases`)

For `j : ℕ` let `Y_j = Q ⋊_{σ^j} P` (`x ∈ P` acts on `Q` as `σ^j(x̄)`; `XG p (actPow act j)`),
so `Y_0 ≅ X` (`σ^0 = 1`) and `Y_1` is `YG p act` up to unfolding. Then `ℤY_j ≅ ℤY_{j+1}` for
every `j`, and for admissible `Q` the groups `Y_0, …, Y_{p-1}` (indexed by `Fin p`) are
pairwise non-isomorphic (Theorem 4.9 with `σ` replaced by `σ^m`, `p ∤ m`).

**Route vs the paper.** `Y_j` is the abstract `Q ⋊_{σ^j} P`, not the unit group
`⟨Q, S, κ^j s⟩`; the paper's description of `Y_j` as such a group is not formalized (for
`j ≠ 1`), and `cor:pbases` does not need it. `ℤY_j ≅ ℤY_{j+1}` is obtained by applying
Theorem 7.3 (`Glob.thm_global`) to `Q` with the action twisted by `σ^j` (Lemma 4.5(c) transfers
since `σ z = z`), instead of re-running Steps 1–2 of the paper with twisted data
(`v'`, `n'_i`, `κ^j`). Neither admissibility nor faithfulness is needed for this part.

* `sigmaBar_pow_apply`, `sigmaBar_pow_p`, `sigmaBar_zbar`: `σ^n x = x v̄^{n φ(x)}`, `σ^p = 1`,
  `σ(z) = z`.
* `sigmaBar_pow_modEq`, `sigmaBar_pow_zbar`: `σ^n` depends on `n mod p`; `σ^n z = z`.
* `lemQc_comp`, `admissible_comp`: Lemma 4.5(c) and admissibility survive twisting the action
  by an automorphism `τ` of `P̄` (with `τ z = z` for Lemma 4.5(c)).
* Uses `XY.thm_noniso_tau` (in `XY.lean`): Theorem 4.9 for `Q ⋊_τ P`, for any `τ` not induced by an
  automorphism of `P` preserving `N`.
* `prop_P_e_pow`: for `p ∤ m`, `σ^m` is not induced (from `prop_P_e`).
* `actPow`, `actPow_add`, `ringEquiv_succ`, `ringEquiv_zero`, `noniso_add`, `group_bases_of`:
  the groups `Y_j` and the two halves of `cor:pbases` for an abstract admissible `Q`.
* `main_theorem_group_bases`: the Lean form of `cor:pbases`, for `Q(D₀)`.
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

/-- `σ` fixes `z = ā^(p^(β-1))` (`φ(ā) = 0`). -/
theorem sigmaBar_zbar : sigmaBar p (zbar (p := p)) = zbar (p := p) := by
  rw [zbar_eq, sigmaBar_spec]
  have ha : phiP p (a p) = 1 := rfl
  rw [map_pow, ha, one_pow, toAdd_one, ZMod.val_zero, pow_zero, mul_one]

/-- `σ^n z = z`. -/
theorem sigmaBar_pow_zbar (n : ℕ) : (sigmaBar p ^ n) (zbar (p := p)) = zbar (p := p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ (sigmaBar p) n, MulAut.mul_apply, sigmaBar_zbar, ih]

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

/-- Lemma 4.5(c) is invariant under `act ↦ act ∘ τ` when `τ z = z`. -/
theorem lemQc_comp (τ : Pbar p ≃* Pbar p) (hτ : τ (zbar (p := p)) = zbar (p := p))
    (hQc : Semi.LemQc act) : Semi.LemQc (act.comp τ.toMonoidHom) := by
  intro e he hne
  show Semi.actQQ act (τ (zbar (p := p))) e ≠ e
  rw [hτ]
  exact hQc e he hne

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
    Nonempty (XG p (actPow act (j + m)) ≃* XG p ((actPow act j).comp (sigmaBar p ^ m).toMonoidHom)) :=
  sd_mulEquiv_of_eq (congrArg (fun φ => φ.comp (QuotientGroup.mk' (N p))) (actPow_add act j m))

/-- `ℤY_j ≅ ℤY_{j+1}` (Theorem 7.3 for the action twisted by `σ^j`). -/
theorem ringEquiv_succ {q b : ℕ} [Fact q.Prime] (hQc : Semi.LemQc act) (hQ : Nat.card Qg = q ^ b)
    (hpq : p ^ gammaP p ∣ q + 1) (hQe : ∀ x : Qg, x ^ q = 1) (j : ℕ) :
    Nonempty (MonoidAlgebra ℤ (XG p (actPow act j)) ≃+*
      MonoidAlgebra ℤ (XG p (actPow act (j + 1)))) := by
  have hQc' : Semi.LemQc (actPow act j) :=
    lemQc_comp p act (sigmaBar p ^ j) (sigmaBar_pow_zbar p j) hQc
  obtain ⟨e₁⟩ := Glob.thm_global hQc' hQ hpq hQe
  have h : (actPow act j).comp (sigmaBar p).toMonoidHom = actPow act (j + 1) := by
    rw [actPow_add, pow_one]
  obtain ⟨e₂⟩ := sd_ringEquiv_of_eq
    (congrArg (fun φ => φ.comp (QuotientGroup.mk' (N p))) h)
  exact ⟨e₁.trans e₂⟩

/-- `ℤY_0 ≅ ℤY_j` for every `j`. -/
theorem ringEquiv_zero {q b : ℕ} [Fact q.Prime] (hQc : Semi.LemQc act) (hQ : Nat.card Qg = q ^ b)
    (hpq : p ^ gammaP p ∣ q + 1) (hQe : ∀ x : Qg, x ^ q = 1) (j : ℕ) :
    Nonempty (MonoidAlgebra ℤ (XG p (actPow act 0)) ≃+* MonoidAlgebra ℤ (XG p (actPow act j))) := by
  induction j with
  | zero => exact ⟨RingEquiv.refl _⟩
  | succ j ih =>
    obtain ⟨e₁⟩ := ih
    obtain ⟨e₂⟩ := ringEquiv_succ act hQc hQ hpq hQe j
    exact ⟨e₁.trans e₂⟩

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

variable {act} in
/-- `cor:pbases` for an admissible, faithful action satisfying the hypotheses of Theorem 7.3. -/
theorem group_bases_of {q b : ℕ} [Fact q.Prime] (hQc : Semi.LemQc act) (hQ : Nat.card Qg = q ^ b)
    (hpq : p ^ gammaP p ∣ q + 1) (hQe : ∀ x : Qg, x ^ q = 1) (hfaith : Function.Injective act)
    (hadm : Admissible p act) :
    (∀ i j : Fin p, i ≠ j → IsEmpty (XG p (actPow act i) ≃* XG p (actPow act j))) ∧
      (∀ i j : Fin p, Nonempty (MonoidAlgebra ℤ (XG p (actPow act i)) ≃+*
        MonoidAlgebra ℤ (XG p (actPow act j)))) := by
  have hpq' : p ≠ q := p_ne_q hpq
  have hlt : ∀ i j : Fin p, (i : ℕ) < j →
      IsEmpty (XG p (actPow act i) ≃* XG p (actPow act j)) := by
    intro i j hij
    have hm : ¬ p ∣ ((j : ℕ) - i) := fun hd =>
      absurd (Nat.le_of_dvd (by omega) hd) (by have := j.2; omega)
    have h := noniso_add act hQ hpq' hfaith hadm i ((j : ℕ) - i) hm
    rwa [Nat.add_sub_cancel' hij.le] at h
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
    · exact hlt i j h
    · exact ⟨fun f => (hlt j i h).false f.symm⟩
  · obtain ⟨ei⟩ := ringEquiv_zero act hQc hQ hpq hQe i
    obtain ⟨ej⟩ := ringEquiv_zero act hQc hQ hpq hQe j
    exact ⟨ei.symm.trans ej⟩

end Bases

/-- `cor:pbases`: for every odd prime `p` and prime `q ≡ -1 (mod p^β)` there are `p` pairwise
non-isomorphic groups of order `p^(16 or 14) · q^(2p + 6p²)` with isomorphic integral group
rings: `Y_j = Q(D₀) ⋊_{σ^j} P`, `j = 0, …, p − 1`. -/
theorem main_theorem_group_bases (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ^ (if p = 3 then 3 else 2) ∣ q + 1) :
    ∃ (G : Fin p → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = p ^ (if p = 3 then 16 else 14) * q ^ (2 * p + 6 * p ^ 2)) ∧
      (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
      (∀ i j, Nonempty (MonoidAlgebra ℤ (G i) ≃+* MonoidAlgebra ℤ (G j))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p ≠ 2) := ⟨hp2⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpq' : p ^ gammaP p ∣ q + 1 := hpq
  have hQ : Nat.card (Q (Adm.D0 hpq')) = q ^ (2 * p + 6 * p ^ 2) := card_Q _ (card_kF q)
  obtain ⟨hne, hiso⟩ := group_bases_of (act := actQ (Adm.D0 hpq'))
    (Semi.lemQc_D hpq' _ (Adm.D0_zeta_prim hpq')) hQ hpq'
    (fun x => pow_char_Q (Adm.D0 hpq') x)
    (actQ_injective (Adm.D0 hpq') (Adm.D0_zeta_prim hpq')) (Adm.admissible_D0 hpq')
  refine ⟨fun i => XG p (actPow (actQ (Adm.D0 hpq')) i), fun i => inferInstance,
    fun i => ?_, hne, hiso⟩
  rw [card_XG, hQ, ← card_P, card_P', mul_comm]

end OddIso

end
