module

public import OddIso.GroupP3
public import OddIso.Tools

@[expose] public section

/-!
# The groups `X`, `Y`, `Ā`, and non-isomorphism (Section 5 of the paper)

Everything here is generic in the group `Q` and the action `act : P̄ →* Aut Q`. The only
inputs about `Q` are:
* `Q` is finite of order `q^b` for a prime `q ≠ p` (`hQ`);
* `P̄` acts faithfully (`hfaith`), so `C_P(Q) = N`.

The main theorem instantiates `Q = Q D` and `act = actQ D` (`GroupQ.lean`).

Contents:
* `XG = Q ⋊ P` (`P` acting through `P̄`), `YG = Q ⋊_σ P` (through `σ̄`), `XbarG = Q ⋊ P̄`;
* `Abar`, the automorphisms of `P̄ ≅ (Q ⋊ P̄)/Q` induced by automorphisms of `Q ⋊ P̄`, and
  `Admissible` (Definition 5.2, `def:adm`: `Ā = Inn(P̄)`);
* `abar_iff`: Lemma 5.5 (`lem:induced`);
* `Yτ_equiv_pullback`, `Y_equiv_pullback`: `Q ⋊_τ P ≅ H_τ`, the twisted pullback of
  `hertweck_16_14`; so `Y ≅ H`;
* `hker₁`, `hker₂`: the kernel conditions of `hertweck_16_14`;
* `thm_noniso_tau`, `thm_noniso`: Proposition 5.1 (`prop:crit`) for `X` and `Q ⋊_τ P`:
  `X ≇ Q ⋊_τ P` for admissible pairs and `τ` not induced by an automorphism of `P` preserving
  `N`; in particular `X ≇ Y` (`τ = σ`; Corollary 5.3, `cor:noniso`).

`Y` here is the abstract group `Q ⋊_σ P`; the unit group `⟨Q, S, d⟩ ≤ (ℚX)ˣ` of the paper
and the isomorphism with it (Lemmas 4.3 and 4.4) are in `Kappa.lean`.

Conventions. Lean's `P` is the opposite of the paper's group (`GroupP.lean`), and the paper's
right action `x ↦ x^g` of `P̄` on `Q` becomes the left action `act g`. Lean's
`XG = Q ⋊ P` is isomorphic to the paper's `X = Q ⋊ P` via `(q, g) ↦ q g⁻¹`, and likewise for
`YG` and `XbarG`; under these isomorphisms `Abar` and `Admissible` are the paper's `Ā` and
`def:adm`, and inner automorphisms correspond to inner automorphisms. In `ℚX`, the
anti-automorphism induced by `x ↦ x⁻¹` relates the two conventions and fixes `κ` and `d`.
-/

noncomputable section

namespace OddIso

open scoped Pointwise

/-- `|N ⋊ G| = |N| |G|` for any action. -/
theorem card_semidirect {Nn G : Type} [Group Nn] [Group G] (φ : G →* MulAut Nn) :
    Nat.card (SemidirectProduct Nn G φ) = Nat.card Nn * Nat.card G := by
  have e : SemidirectProduct Nn G φ ≃ Nn × G :=
    ⟨fun x => (x.left, x.right), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]

/-- In a finite group, a normal `r`-subgroup `H` of index prime to `r` contains every
`r`-subgroup. -/
theorem le_of_normal_sylow {G : Type} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    (H : Subgroup G) [hn : H.Normal] (hH : IsPGroup r H) (hi : ¬ r ∣ H.index)
    {K : Subgroup G} (hK : IsPGroup r K) : K ≤ H := by
  obtain ⟨S, hS⟩ := hK.exists_le_sylow
  have : Unique (Sylow r G) := Sylow.unique_of_normal (hH.toSylow hi) hn
  have hSH : S = hH.toSylow hi := Subsingleton.elim _ _
  calc K ≤ S := hS
    _ = H := by rw [hSH]; rfl

/-- In a finite group, a normal `r`-subgroup `L` lies in every subgroup `H` of index prime to
`r` that is an `r`-group (i.e. in every Sylow `r`-subgroup). -/
theorem normal_le_sylow {G : Type} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    (H : Subgroup G) (hH : IsPGroup r H) (hi : ¬ r ∣ H.index)
    (L : Subgroup G) [hL : L.Normal] (hLr : IsPGroup r L) : L ≤ H := by
  obtain ⟨S, hS⟩ := hLr.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (hH.toSylow hi) S
  intro y hy
  have hy' : g * y * g⁻¹ ∈ L := hL.conj_mem y hy g
  have hS' : g * y * g⁻¹ ∈ ((g • hH.toSylow hi : Sylow r G) : Subgroup G) := by
    rw [hg]; exact hS hy'
  have hS2 : g * y * g⁻¹ ∈ MulAut.conj g • H := by
    convert hS' using 1
    rw [Sylow.coe_subgroup_smul]; rfl
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hS2
  simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hS2

theorem not_dvd_pow_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (b : ℕ) :
    ¬ p ∣ q ^ b := fun h =>
  hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h))

section Defs

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {Qg : Type} [Group Qg]
  (act : Pbar p →* MulAut Qg)

/-- `X = Q ⋊ P`, with `P` acting through `P̄`. -/
abbrev XG : Type := SemidirectProduct Qg (P p) (act.comp (QuotientGroup.mk' (N p)))

/-- `Y = Q ⋊_σ P`: `x ∈ P` acts on `Q` as `σ(x̄)`. By Lemma 4.4 it is isomorphic
to the paper's `Y_1`. -/
abbrev YG : Type :=
  SemidirectProduct Qg (P p) ((act.comp (sigmaBar p).toMonoidHom).comp (QuotientGroup.mk' (N p)))

/-- `Q ⋊ P̄`. -/
abbrev XbarG : Type := SemidirectProduct Qg (Pbar p) act

/-- `Ā`: the automorphisms of `P̄ ≅ (Q ⋊ P̄)/Q` induced by automorphisms of `Q ⋊ P̄`. -/
def Abar : Set (Pbar p ≃* Pbar p) :=
  {ρ | ∃ β : XbarG p act ≃* XbarG p act, ∀ x : XbarG p act,
      SemidirectProduct.rightHom (β x) = ρ (SemidirectProduct.rightHom x)}

/-- Definition 5.2 (`def:adm`): the pair is admissible if `Ā = Inn(P̄)`.
(`Inn(P̄) ⊆ Ā` always holds.) -/
def Admissible : Prop := ∀ ρ ∈ Abar p act, ∃ g : Pbar p, ρ = MulAut.conj g

theorem card_XG : Nat.card (XG p act) = Nat.card Qg * p ^ (11 + tauP p + gammaP p) := by
  rw [card_semidirect, card_P]

theorem card_YG : Nat.card (YG p act) = Nat.card Qg * p ^ (11 + tauP p + gammaP p) := by
  rw [card_semidirect, card_P]

/-- `Inn(P̄) ⊆ Ā`. -/
theorem conj_mem_Abar (g : Pbar p) : MulAut.conj g ∈ Abar p act := by
  refine ⟨MulAut.conj (SemidirectProduct.inr g), fun x => ?_⟩
  simp [MulAut.conj_apply]

end Defs

namespace XY

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)] {Qg : Type} [Group Qg]
  (act : Pbar p →* MulAut Qg)

/-! ### The normal subgroups `N₁ = Q`, `N₂ = N` of `X` -/

/-- `Q` as a subgroup of `X`. -/
def N₁ : Subgroup (XG p act) := (SemidirectProduct.inl : Qg →* XG p act).range

/-- `N` as a subgroup of `X`. -/
def N₂ : Subgroup (XG p act) := (N p).map (SemidirectProduct.inr : P p →* XG p act)

instance N₁_normal : (N₁ p act).Normal := by
  rw [N₁, SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

theorem N₁_inf_N₂ : N₁ p act ⊓ N₂ p act = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨q, rfl⟩, ⟨n, -, hn⟩⟩
  have h1 : n = 1 := by simpa using congrArg SemidirectProduct.right hn
  subst h1
  rw [Subgroup.mem_bot, ← hn, map_one]

/-- `X/Q ≅ P`. -/
def e₁ : XG p act ⧸ N₁ p act ≃* P p :=
  (QuotientGroup.quotientMulEquivOfEq
      (by rw [N₁, SemidirectProduct.range_inl_eq_ker_rightHom])).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective)

/-- `X → Q ⋊ P̄`, `(q, x) ↦ (q, x̄)`. -/
def toXbar : XG p act →* XbarG p act :=
  SemidirectProduct.map (MonoidHom.id Qg) (QuotientGroup.mk' (N p)) (fun _ => rfl)

theorem toXbar_surjective : Function.Surjective (toXbar p act) := by
  intro y
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective y.right
  exact ⟨⟨y.left, x⟩, SemidirectProduct.ext rfl hx⟩

theorem toXbar_ker : (toXbar p act).ker = N₂ p act := by
  ext x
  rw [MonoidHom.mem_ker, N₂, Subgroup.mem_map]
  constructor
  · intro hx
    have hl : x.left = 1 := by
      simpa [toXbar, SemidirectProduct.map_left, SemidirectProduct.map_right] using
        congrArg SemidirectProduct.left hx
    have hr : (x.right : Pbar p) = 1 := by
      simpa [toXbar, SemidirectProduct.map_left, SemidirectProduct.map_right] using
        congrArg SemidirectProduct.right hx
    refine ⟨x.right, (QuotientGroup.eq_one_iff _).mp hr, ?_⟩
    refine SemidirectProduct.ext ?_ ?_ <;> simp [hl]
  · rintro ⟨n, hn, rfl⟩
    refine SemidirectProduct.ext ?_ ?_
    · simp [toXbar]
    · exact (QuotientGroup.eq_one_iff n).mpr hn

instance N₂_normal : (N₂ p act).Normal := by
  rw [← toXbar_ker]; infer_instance

/-- `X/N ≅ Q ⋊ P̄`. -/
def e₂ : XG p act ⧸ N₂ p act ≃* XbarG p act :=
  (QuotientGroup.quotientMulEquivOfEq (toXbar_ker p act).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toXbar_surjective p act))

/-- `X → P̄`. -/
def toPbarX : XG p act →* Pbar p := (QuotientGroup.mk' (N p)).comp SemidirectProduct.rightHom

theorem toPbarX_ker : (toPbarX p act).ker = N₁ p act ⊔ N₂ p act := by
  apply le_antisymm
  · intro x hx
    have hr : x.right ∈ N p := (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hx)
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨x.left, rfl⟩)
      (Subgroup.mem_sup_right ⟨x.right, hr, rfl⟩)
  · refine sup_le ?_ ?_
    · rintro _ ⟨q, rfl⟩
      simp [toPbarX, MonoidHom.mem_ker]
    · rintro _ ⟨n, hn, rfl⟩
      simpa [toPbarX, MonoidHom.mem_ker] using hn

theorem toPbarX_surjective : Function.Surjective (toPbarX p act) :=
  (QuotientGroup.mk'_surjective (N p)).comp SemidirectProduct.rightHom_surjective

/-- `X/QN ≅ P̄`. -/
def e₀ : XG p act ⧸ (N₁ p act ⊔ N₂ p act) ≃* Pbar p :=
  (QuotientGroup.quotientMulEquivOfEq (toPbarX_ker p act).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toPbarX_surjective p act))

theorem e_compat₁ (x : XG p act ⧸ N₁ p act) :
    e₀ p act (rho₁ (N₁ p act) (N₂ p act) x) = (e₁ p act x : Pbar p) := by
  induction x using QuotientGroup.induction_on with
  | H g => rfl

theorem e_compat₂ (y : XG p act ⧸ N₂ p act) :
    e₀ p act (rho₂ (N₁ p act) (N₂ p act) y) = SemidirectProduct.rightHom (e₂ p act y) := by
  induction y using QuotientGroup.induction_on with
  | H g => rfl

/-- `τ` transported to `X/QN`. -/
def στ' (τ : Pbar p ≃* Pbar p) : (XG p act ⧸ (N₁ p act ⊔ N₂ p act)) ≃* (XG p act ⧸ (N₁ p act ⊔ N₂ p act)) :=
  (e₀ p act).trans (τ.trans (e₀ p act).symm)

/-- `Q ⋊_τ P` is the twisted pullback along `τ` (`Y_equiv_pullback` is the case `τ = σ`). -/
theorem Yτ_equiv_pullback (τ : Pbar p ≃* Pbar p) :
    Nonempty (XG p (act.comp τ.toMonoidHom) ≃*
      twistedPullback (N₁ p act) (N₂ p act) (στ' p act τ)) := by
  let snd : XG p (act.comp τ.toMonoidHom) →* XbarG p act :=
    SemidirectProduct.map (MonoidHom.id Qg)
      (τ.toMonoidHom.comp (QuotientGroup.mk' (N p))) (fun _ => rfl)
  let F₀ : XG p (act.comp τ.toMonoidHom) →* (XG p act ⧸ N₁ p act) × (XG p act ⧸ N₂ p act) :=
    ((e₁ p act).symm.toMonoidHom.comp SemidirectProduct.rightHom).prod
      ((e₂ p act).symm.toMonoidHom.comp snd)
  have hmem : ∀ y, F₀ y ∈ twistedPullback (N₁ p act) (N₂ p act) (στ' p act τ) := by
    intro y
    show στ' p act τ (rho₁ _ _ ((e₁ p act).symm y.right)) = rho₂ _ _ ((e₂ p act).symm (snd y))
    apply (e₀ p act).injective
    simp only [στ', MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [e_compat₁, e_compat₂, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl
  let F : XG p (act.comp τ.toMonoidHom) →* twistedPullback (N₁ p act) (N₂ p act) (στ' p act τ) :=
    F₀.codRestrict _ hmem
  have hinj : Function.Injective F := by
    intro y y' h
    have h1 : (e₁ p act).symm y.right = (e₁ p act).symm y'.right :=
      congrArg (fun z : twistedPullback (N₁ p act) (N₂ p act) (στ' p act τ) =>
        (z : (XG p act ⧸ N₁ p act) × (XG p act ⧸ N₂ p act)).1) h
    have h2 : (e₂ p act).symm (snd y) = (e₂ p act).symm (snd y') :=
      congrArg (fun z : twistedPullback (N₁ p act) (N₂ p act) (στ' p act τ) =>
        (z : (XG p act ⧸ N₁ p act) × (XG p act ⧸ N₂ p act)).2) h
    have h3 := congrArg (fun z : XbarG p act => z.left) ((e₂ p act).symm.injective h2)
    exact SemidirectProduct.ext h3 ((e₁ p act).symm.injective h1)
  have hsurj : Function.Surjective F := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : στ' p act τ (rho₁ _ _ a) = rho₂ _ _ b := hab
    have hr : SemidirectProduct.rightHom (e₂ p act b) = τ ((e₁ p act a : P p) : Pbar p) := by
      have := congrArg (e₀ p act) hab'
      simp only [στ', MulEquiv.trans_apply, MulEquiv.apply_symm_apply] at this
      rw [e_compat₁, e_compat₂] at this
      exact this.symm
    refine ⟨⟨(e₂ p act b).left, e₁ p act a⟩, ?_⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · show (e₁ p act).symm (e₁ p act a) = a
      exact (e₁ p act).symm_apply_apply a
    · show (e₂ p act).symm (snd ⟨(e₂ p act b).left, e₁ p act a⟩) = b
      rw [MulEquiv.symm_apply_eq]
      exact SemidirectProduct.ext rfl hr.symm
  exact ⟨MulEquiv.ofBijective F ⟨hinj, hsurj⟩⟩

/-- `Y ≅ H`, the twisted pullback (Hertweck's Remark 16.15(2)). -/
theorem Y_equiv_pullback :
    Nonempty (YG p act ≃* twistedPullback (N₁ p act) (N₂ p act) (στ' p act (sigmaBar p))) :=
  Yτ_equiv_pullback p act (sigmaBar p)

/-! ### Kernels of surjections (for `hertweck_16_14`) -/

variable {q b : ℕ} [hq : Fact q.Prime] [Finite Qg]

instance finite_P : Finite (P p) :=
  Nat.finite_of_card_ne_zero (by rw [card_P]; exact pow_ne_zero _ hp.out.ne_zero)

instance finite_semidirect {Nn G : Type} [Group Nn] [Group G] [Finite Nn] [Finite G]
    (φ : G →* MulAut Nn) : Finite (SemidirectProduct Nn G φ) :=
  Finite.of_equiv (Nn × G)
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.left, x.right), fun _ => rfl, fun _ => rfl⟩

theorem isPGroup_P : IsPGroup p (P p) := IsPGroup.of_card (card_P p)

omit [Finite Qg] in
theorem card_N₁ : Nat.card (N₁ p act) = Nat.card Qg :=
  (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv).symm

omit [Finite Qg] in
theorem card_N₂ : Nat.card (N₂ p act) = Nat.card (N p) := by
  rw [N₂, Subgroup.card_map_of_injective SemidirectProduct.inr_injective]

theorem index_N₁ : (N₁ p act).index = p ^ (11 + tauP p + gammaP p) := by
  have h := (N₁ p act).card_mul_index
  rw [card_N₁, card_XG] at h
  have : Nat.card Qg ≠ 0 := Nat.card_pos.ne'
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero this) h

/-- A surjection `X → X/Q` has kernel `Q`: the kernel is a `q`-group, and `Q` is a normal
Sylow `q`-subgroup. -/
theorem hker₁ (hQ : Nat.card Qg = q ^ b) (hpq : p ≠ q) :
    ∀ f : XG p act →* XG p act ⧸ N₁ p act, Function.Surjective f → f.ker = N₁ p act := by
  intro f hf
  have hquot : Nat.card (XG p act ⧸ N₁ p act) = p ^ (11 + tauP p + gammaP p) := by
    rw [Nat.card_congr (e₁ p act).toEquiv, card_P]
  have hcard : Nat.card f.ker = q ^ b := by
    have h1 := f.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, hquot,
      card_XG, hQ] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h1
  have hN₁ : IsPGroup q (N₁ p act) := IsPGroup.of_card ((card_N₁ p act).trans hQ)
  have hi : ¬ q ∣ (N₁ p act).index := by
    rw [index_N₁]; exact not_dvd_pow_of_ne hq.out hp.out (Ne.symm hpq) _
  have hle : f.ker ≤ N₁ p act :=
    le_of_normal_sylow (N₁ p act) hN₁ hi (IsPGroup.of_card hcard)
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard, card_N₁, hQ])

omit [Finite Qg] in
/-- `C_P(Q) = N`, from the faithfulness of `P̄` on `Q`. -/
theorem centralizer_Q (hfaith : Function.Injective act) (x : P p) :
    (∀ q : Qg, act (QuotientGroup.mk' (N p) x) q = q) ↔ x ∈ N p := by
  constructor
  · intro h
    have h1 : act (QuotientGroup.mk' (N p) x) = act 1 := by
      rw [map_one]; exact MulEquiv.ext h
    exact (QuotientGroup.eq_one_iff x).mp (hfaith h1)
  · intro hx q
    have : QuotientGroup.mk' (N p) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [this, map_one]
    rfl

/-- A surjection `X → X/N` has kernel `N`: the kernel `L` is a normal `p`-subgroup with
`L ∩ Q = 1`, so `[L, Q] = 1`; `L` lies in the Sylow `p`-subgroup `P`, hence in `C_P(Q) = N`. -/
theorem hker₂ (hQ : Nat.card Qg = q ^ b) (hpq : p ≠ q) (hfaith : Function.Injective act) :
    ∀ f : XG p act →* XG p act ⧸ N₂ p act, Function.Surjective f → f.ker = N₂ p act := by
  intro f hf
  set L := f.ker with hLdef
  have hLcard : Nat.card L = Nat.card (N₂ p act) := by
    have h1 := L.card_mul_index
    have h2 := (N₂ p act).card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top] at h1
    have hi : (N₂ p act).index = Nat.card (XG p act ⧸ N₂ p act) := rfl
    rw [hi] at h2
    have hpos : 0 < Nat.card (XG p act ⧸ N₂ p act) := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  have hNcard : Nat.card (N p) = p ^ (6 + tauP p) := (prop_P_a p).1
  have hLp : IsPGroup p L := IsPGroup.of_card ((hLcard.trans (card_N₂ p act)).trans hNcard)
  have hLQ : L ⊓ N₁ p act = ⊥ := by
    apply disjoint_iff.mp
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hLcard, card_N₂, hNcard, card_N₁, hQ]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp.out hq.out).2 hpq)
  have hLP : L ≤ (SemidirectProduct.inr : P p →* XG p act).range := by
    have hH : IsPGroup p (SemidirectProduct.inr : P p →* XG p act).range := by
      rw [MonoidHom.range_eq_map]
      exact ((isPGroup_P p).of_equiv Subgroup.topEquiv.symm).map _
    have hi : ¬ p ∣ (SemidirectProduct.inr : P p →* XG p act).range.index := by
      have h := (SemidirectProduct.inr : P p →* XG p act).range.card_mul_index
      rw [← Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv,
        card_P, card_XG, hQ, mul_comm (q ^ b)] at h
      rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h]
      exact not_dvd_pow_of_ne hp.out hq.out hpq _
    exact normal_le_sylow _ hH hi L hLp
  have hLN : L ≤ N₂ p act := by
    intro y hy
    obtain ⟨x, rfl⟩ := hLP hy
    refine ⟨x, (centralizer_Q p act hfaith x).mp fun q => ?_, rfl⟩
    set A : XG p act := SemidirectProduct.inr x
    set B : XG p act := SemidirectProduct.inl q
    have hB : B ∈ N₁ p act := ⟨q, rfl⟩
    have hcL : A * B * A⁻¹ * B⁻¹ ∈ L := by
      have := (inferInstance : L.Normal).conj_mem A⁻¹ (inv_mem hy) B
      rw [show A * B * A⁻¹ * B⁻¹ = A * (B * A⁻¹ * B⁻¹) by group]
      exact mul_mem hy this
    have hcN : A * B * A⁻¹ * B⁻¹ ∈ N₁ p act :=
      mul_mem ((inferInstance : (N₁ p act).Normal).conj_mem B hB A) (inv_mem hB)
    have h1 : A * B * A⁻¹ * B⁻¹ = 1 := by
      have : A * B * A⁻¹ * B⁻¹ ∈ L ⊓ N₁ p act := ⟨hcL, hcN⟩
      rwa [hLQ, Subgroup.mem_bot] at this
    have h2 : A * B * A⁻¹ = B := mul_inv_eq_one.mp h1
    have h3 : A * B * A⁻¹ =
        SemidirectProduct.inl (((act.comp (QuotientGroup.mk' (N p))) x) q) := by
      rw [SemidirectProduct.inl_aut, map_inv]
    rw [h3] at h2
    exact SemidirectProduct.inl_injective h2
  exact Subgroup.eq_of_le_of_card_ge hLN (by rw [hLcard])

/-! ### Lemma 5.5 (`lem:induced`) -/

/-- An automorphism `β` of `Q ⋊ P̄` over `ρ` can be composed with conjugation by an element
of `Q` so that it maps `P̄` onto itself (`β(P̄)` and `P̄` are Sylow `p`-subgroups). -/
theorem abar_normalise (hQ : Nat.card Qg = q ^ b) (hpq : p ≠ q) (ρ : Pbar p ≃* Pbar p)
    (β : XbarG p act ≃* XbarG p act)
    (hβ : ∀ x, SemidirectProduct.rightHom (β x) = ρ (SemidirectProduct.rightHom x)) :
    ∃ β' : XbarG p act ≃* XbarG p act,
      (∀ x, SemidirectProduct.rightHom (β' x) = ρ (SemidirectProduct.rightHom x)) ∧
      ∀ g : Pbar p, β' (SemidirectProduct.inr g) = SemidirectProduct.inr (ρ g) := by
  set H : Subgroup (XbarG p act) := (SemidirectProduct.inr : Pbar p →* XbarG p act).range
    with hHdef
  have hPbar : IsPGroup p (Pbar p) := (isPGroup_P p).to_quotient (N p)
  have hH : IsPGroup p H := by
    rw [hHdef, MonoidHom.range_eq_map]
    exact (hPbar.of_equiv Subgroup.topEquiv.symm).map _
  have hcardH : Nat.card H = Nat.card (Pbar p) :=
    (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv).symm
  have hidx : H.index = Nat.card Qg := by
    have h := H.card_mul_index
    rw [hcardH, card_semidirect, mul_comm (Nat.card Qg)] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  have hndvd : ¬ p ∣ H.index := by
    rw [hidx, hQ]; exact not_dvd_pow_of_ne hp.out hq.out hpq _
  set H' : Subgroup (XbarG p act) := H.map (β : XbarG p act →* XbarG p act) with hH'def
  have hH' : IsPGroup p H' := hH.map _
  have hndvd' : ¬ p ∣ H'.index := by
    rw [hH'def, Subgroup.index_map_equiv H β]
    exact hndvd
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (XbarG p act) (hH.toSylow hndvd) (hH'.toSylow hndvd')
  have hc' : MulAut.conj c • H = H' := by
    have := congrArg (fun S : Sylow p (XbarG p act) => (S : Subgroup (XbarG p act))) hc
    simp only [Sylow.coe_subgroup_smul] at this
    exact this
  set q₀ := c.left
  set g₀ := c.right
  have hcd : c = SemidirectProduct.inl q₀ * SemidirectProduct.inr g₀ :=
    (SemidirectProduct.inl_left_mul_inr_right c).symm
  let β' : XbarG p act ≃* XbarG p act := β.trans (MulAut.conj (SemidirectProduct.inl q₀)⁻¹)
  have hβ'_apply : ∀ x, β' x = (SemidirectProduct.inl q₀)⁻¹ * β x * SemidirectProduct.inl q₀ :=
    fun x => by simp [β']
  have hr : ∀ x, SemidirectProduct.rightHom (β' x) = ρ (SemidirectProduct.rightHom x) := by
    intro x
    rw [hβ'_apply, map_mul, map_mul, map_inv, SemidirectProduct.rightHom_inl, hβ]
    simp
  refine ⟨β', hr, fun g => ?_⟩
  have hmem' : β (SemidirectProduct.inr g) ∈ H' :=
    Subgroup.mem_map_of_mem _ ⟨g, rfl⟩
  rw [← hc', Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv] at hmem'
  have hmem : β' (SemidirectProduct.inr g) ∈ H := by
    have e : β' (SemidirectProduct.inr g) = SemidirectProduct.inr g₀ *
        (c⁻¹ * β (SemidirectProduct.inr g) * c) * (SemidirectProduct.inr g₀)⁻¹ := by
      rw [hβ'_apply, hcd]; group
    rw [e]
    exact H.mul_mem (H.mul_mem ⟨g₀, rfl⟩ hmem') (H.inv_mem ⟨g₀, rfl⟩)
  obtain ⟨h, hh⟩ := hmem
  have : h = ρ g := by
    have := congrArg SemidirectProduct.rightHom hh
    rwa [SemidirectProduct.rightHom_inr, hr, SemidirectProduct.rightHom_inr] at this
  rw [← hh, this]

/-- Lemma 5.5 (`lem:induced`): `ρ ∈ Ā` iff some `α ∈ Aut(Q)` satisfies
`α(g · x) = ρ(g) · α(x)`. -/
theorem abar_iff (hQ : Nat.card Qg = q ^ b) (hpq : p ≠ q) (ρ : Pbar p ≃* Pbar p) :
    ρ ∈ Abar p act ↔
      ∃ α : Qg ≃* Qg, ∀ (g : Pbar p) (x : Qg), α (act g x) = act (ρ g) (α x) := by
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨β', hβ'r, hβ'P⟩ := abar_normalise p act hQ hpq ρ β hβ
    have hker : ∀ x : Qg, ∃ x' : Qg,
        β' (SemidirectProduct.inl x) = SemidirectProduct.inl x' := by
      intro x
      have : SemidirectProduct.rightHom (β' (SemidirectProduct.inl x)) = 1 := by
        rw [hβ'r, SemidirectProduct.rightHom_inl, map_one]
      exact ⟨(β' (SemidirectProduct.inl x)).left, SemidirectProduct.ext rfl this⟩
    choose αf hαf using hker
    let αh : Qg →* Qg :=
      { toFun := αf
        map_one' := SemidirectProduct.inl_injective (by rw [← hαf, map_one, map_one])
        map_mul' := fun x y => SemidirectProduct.inl_injective (by
          rw [← hαf, map_mul, map_mul, map_mul, hαf, hαf]) }
    have hαinj : Function.Injective αh := fun x y hxy =>
      SemidirectProduct.inl_injective (β'.injective (by
        show β' _ = β' _; rw [hαf, hαf]; exact congrArg _ hxy))
    let α : Qg ≃* Qg := MulEquiv.ofBijective αh (Finite.injective_iff_bijective.mp hαinj)
    refine ⟨α, fun g x => SemidirectProduct.inl_injective (N := Qg) (G := Pbar p) (φ := act) ?_⟩
    have := congrArg β' (SemidirectProduct.inl_aut (N := Qg) (G := Pbar p) (φ := act) g x)
    simp only [map_mul, hβ'P] at this
    show SemidirectProduct.inl (αf _) = _
    rw [← hαf, this, hαf, SemidirectProduct.inl_aut, map_inv]
    rfl
  · rintro ⟨α, hα⟩
    have h₁ : ∀ g, α.toMonoidHom.comp (act g).toMonoidHom =
        (act (ρ g)).toMonoidHom.comp α.toMonoidHom := fun g => by
      refine MonoidHom.ext fun x => ?_; exact hα g x
    have h₂ : ∀ g, α.symm.toMonoidHom.comp (act g).toMonoidHom =
        (act (ρ.symm g)).toMonoidHom.comp α.symm.toMonoidHom := fun g => by
      refine MonoidHom.ext fun x => ?_
      apply α.injective
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      rw [hα, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    let F := SemidirectProduct.map α.toMonoidHom ρ.toMonoidHom h₁
    let G := SemidirectProduct.map α.symm.toMonoidHom ρ.symm.toMonoidHom h₂
    let β : XbarG p act ≃* XbarG p act := MonoidHom.toMulEquiv F G
      (by ext <;> simp [F, G]) (by ext <;> simp [F, G])
    exact ⟨β, fun x => SemidirectProduct.map_right α.toMonoidHom ρ.toMonoidHom h₁ x⟩

/-! ### Non-isomorphism (Proposition 5.1, Corollary 5.3) -/

/-- Proposition 5.1 (`prop:crit`) for `X` and `Q ⋊_τ P`, with `τ` not induced by an
automorphism of `P` preserving `N`: if the pair is admissible, then `X ≇ Q ⋊_τ P`. -/
theorem thm_noniso_tau (τ : Pbar p ≃* Pbar p) (hQ : Nat.card Qg = q ^ b) (hpq : p ≠ q)
    (hfaith : Function.Injective act) (hadm : Admissible p act)
    (hτ : ¬ ∃ β : P p ≃* P p, (N p).map β.toMonoidHom = N p ∧
      ∀ x : P p, ((β x : P p) : Pbar p) = τ x) :
    IsEmpty (XG p act ≃* XG p (act.comp τ.toMonoidHom)) := by
  refine ⟨fun eXY => ?_⟩
  obtain ⟨eYH⟩ := Yτ_equiv_pullback p act τ
  obtain ⟨φ₁, φ₂, ψ₁, ψ₂, h₁, h₂, hστ⟩ :=
    (hertweck_16_14 (N₁ p act) (N₂ p act) (στ' p act τ) (N₁_inf_N₂ p act)
      (hker₁ p act hQ hpq) (hker₂ p act hQ hpq hfaith)).mp ⟨eXY.trans eYH⟩
  let ψ₁' : Pbar p ≃* Pbar p := (e₀ p act).symm.trans (ψ₁.trans (e₀ p act))
  let ψ₂' : Pbar p ≃* Pbar p := (e₀ p act).symm.trans (ψ₂.trans (e₀ p act))
  let φ₁' : P p ≃* P p := (e₁ p act).symm.trans (φ₁.trans (e₁ p act))
  have hφ₁' : ∀ x : P p, ((φ₁' x : P p) : Pbar p) = ψ₁' x := by
    intro x
    obtain ⟨y, rfl⟩ := (e₁ p act).surjective x
    have h0 : ((e₁ p act y : P p) : Pbar p) = e₀ p act (rho₁ _ _ y) := (e_compat₁ p act y).symm
    simp only [φ₁', ψ₁', MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rw [h0, MulEquiv.symm_apply_apply, ← h₁, e_compat₁]
  have hτ' : ∀ t : Pbar p, τ t = ψ₂' (ψ₁'.symm t) := by
    intro t
    have := congrArg (fun f : (XG p act ⧸ (N₁ p act ⊔ N₂ p act)) ≃*
      (XG p act ⧸ (N₁ p act ⊔ N₂ p act)) => e₀ p act (f ((e₀ p act).symm t))) hστ
    simpa [στ', ψ₁', ψ₂'] using this
  have hψ₂' : ψ₂' ∈ Abar p act := by
    refine ⟨(e₂ p act).symm.trans (φ₂.trans (e₂ p act)), fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (e₂ p act).surjective x
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, ψ₂']
    rw [← e_compat₂, ← e_compat₂, h₂, MulEquiv.symm_apply_apply]
  obtain ⟨g, hg⟩ := hadm ψ₂' hψ₂'
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective g
  let β : P p ≃* P p := φ₁'.symm.trans (MulAut.conj g₀)
  have hφN : ∀ x, φ₁' x ∈ N p ↔ x ∈ N p := by
    intro x
    rw [← QuotientGroup.eq_one_iff (φ₁' x), ← QuotientGroup.eq_one_iff x, hφ₁',
      MulEquiv.map_eq_one_iff]
  have hβN : (N p).map β.toMonoidHom = N p := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : φ₁'.symm y ∈ N p := by rw [← hφN, MulEquiv.apply_symm_apply]; exact hy
      exact (N_normal p).conj_mem _ this g₀
    · intro hx
      refine ⟨φ₁' (g₀⁻¹ * x * g₀), ?_, ?_⟩
      · rw [hφN]; simpa using (N_normal p).conj_mem _ hx g₀⁻¹
      · simp [β, MulAut.conj_apply, mul_assoc]
  have hβτ : ∀ x : P p, ((β x : P p) : Pbar p) = τ x := by
    intro x
    rw [hτ', hg]
    have h3 : ((φ₁'.symm x : P p) : Pbar p) = ψ₁'.symm x := by
      rw [MulEquiv.eq_symm_apply, ← hφ₁', MulEquiv.apply_symm_apply]
    simp only [β, MulEquiv.trans_apply, MulAut.conj_apply, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, h3]
  exact hτ ⟨β, hβN, hβτ⟩

/-- Corollary 5.3 (`cor:noniso`) for `j = 0, 1`: if the pair is admissible, then `X ≇ Y`. -/
theorem thm_noniso (hQ : Nat.card Qg = q ^ b) (hpq : p ≠ q) (hfaith : Function.Injective act)
    (hadm : Admissible p act) : IsEmpty (XG p act ≃* YG p act) :=
  thm_noniso_tau p act (sigmaBar p) hQ hpq hfaith hadm (prop_P_e p)

end XY

end OddIso

end
