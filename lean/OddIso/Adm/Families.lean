module

public import OddIso.Adm.Bound

@[expose] public section

/-!
# Explicit automorphisms of `PM` (Proposition 7.3, `prop:six`) and the peeling argument

All of these fix `ā`. In the coordinates `(n, a, (s, t))` of `PM`, with `z = ā^{p^{β-1}}`
(`zEmb h` is the exponent of `z^h`):
* `tw1 k`: `n ↦ n + zEmb (k a₀)` (`ρ₁^k`: `w̄₀ ↦ w̄₀ z^k`);
* `tw2 k`: `n ↦ n + zEmb (k t)` (`ρ₂^k`: `t̄ ↦ t̄ z^k`);
* `tw3 k`: `a₂ ↦ a₂ + k s` (`ρ₃^k`: `s̄ ↦ s̄ v̄^k`);
* `f4 k`: `a₂ ↦ a₂ + k a₁`, `s ↦ s + k t` (`ρ₄^k`: `t̄ ↦ t̄ s̄^k`);
* `f5 k`: `a₂ ↦ a₂ + k tri(a₀)`, `s ↦ s + k a₀` (`ρ₅^k`: `w̄₀ ↦ s̄^k w̄₀`);
* `f6 k` (`p ≥ 5`): `n ↦ n − zEmb (k s)`, `a ↦ a + k (t, tri t + s, C₃ t + t s)`
  (`ρ₆^k`: `s̄ ↦ s̄ w̄₁ z⁻¹`, `t̄ ↦ t̄ w̄₀`, for `k = 1`).

`peel`: if `ρ` has the shape of Lemma 7.2, then composing `ρ` with
`f5, f4, f6`, two inner automorphisms and `tw3, tw1, tw2` (with suitable exponents) gives the
identity. This replaces the counting in Theorem 7.5(a) (`thm:Gamma1`).
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### The embedding `𝔽_p → ℤ/p^β`, `h ↦ h p^{β-1}` -/

section ZEmb

variable (p) in
/-- `h ↦ h p^{β-1}`, as an additive map `𝔽_p → ℤ/p^β`. -/
def zEmbHom : ZMod p →+ ZMod (p ^ gammaP p) :=
  ZMod.lift p ⟨(AddMonoidHom.mulRight ((p : ZMod (p ^ gammaP p)) ^ (gammaP p - 1))).comp
    (Int.castAddHom (ZMod (p ^ gammaP p))), by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom, Int.cast_natCast,
        AddMonoidHom.coe_mulRight]
      rw [← pow_succ', Nat.sub_add_cancel (gammaP_pos p)]
      exact_mod_cast ZMod.natCast_self (p ^ gammaP p)⟩

/-- The exponent of `z^h`, `z = ā^{p^{β-1}}`. -/
def zEmb (h : ZMod p) : ZMod (p ^ gammaP p) := zEmbHom p h

omit [Fact (p ≠ 2)] in
theorem zEmb_add (h h' : ZMod p) : zEmb (h + h') = zEmb h + zEmb h' := map_add _ _ _

omit [Fact (p ≠ 2)] in
@[simp] theorem zEmb_zero : zEmb (0 : ZMod p) = 0 := map_zero _

omit [Fact (p ≠ 2)] in
theorem zEmb_neg (h : ZMod p) : zEmb (-h) = -zEmb h := map_neg _ _

omit [Fact (p ≠ 2)] in
@[simp] theorem zEmb_add_neg (h : ZMod p) : zEmb h + zEmb (-h) = 0 := by
  rw [← zEmb_add, add_neg_cancel, zEmb_zero]

omit [Fact (p ≠ 2)] in
theorem zEmb_eq (h : ZMod p) : zEmb h = ((h.val * p ^ (gammaP p - 1) : ℕ) : ZMod (p ^ gammaP p)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val h]
  rw [zEmb, show ((h.val : ℕ) : ZMod p) = ((h.val : ℤ) : ZMod p) by simp, zEmbHom,
    ZMod.lift_coe]
  simp

omit [Fact (p ≠ 2)] in
theorem pow_zEmb {M : Type} [Monoid M] {ζ : M} (hζ : ζ ^ p ^ gammaP p = 1) (h : ZMod p) :
    ζ ^ (zEmb h).val = (ζ ^ p ^ (gammaP p - 1)) ^ h.val := by
  have : NeZero (p ^ gammaP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [zEmb_eq, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ, ← pow_mul, mul_comm]

omit [Fact (p ≠ 2)] in
theorem exists_zEmb {n : ZMod (p ^ gammaP p)} (hn : p • n = 0) : ∃ h : ZMod p, n = zEmb h := by
  have : NeZero (p ^ gammaP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hb := gammaP_pos p
  have e : p ^ gammaP p = p * p ^ (gammaP p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have hdvd : p ^ gammaP p ∣ p * n.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ← nsmul_eq_mul, hn]
  have hdvd' : p * p ^ (gammaP p - 1) ∣ p * n.val := by rw [← e]; exact hdvd
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left hp.out.pos hdvd'
  have hlt : n.val < p ^ gammaP p := ZMod.val_lt n
  have hm' : m < p := by
    have : p ^ (gammaP p - 1) * m < p ^ (gammaP p - 1) * p := by
      rw [← hm, ← pow_succ, Nat.sub_add_cancel hb]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left this
  refine ⟨(m : ZMod p), ?_⟩
  rw [zEmb_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hm', mul_comm, ← hm, ZMod.natCast_zmod_val]

end ZEmb

/-! ### `C₃` -/

variable (p) in
/-- `C₃(t) = t(t-1)(t-2)/6 = binom(t, 3)`. -/
def C3 (t : ZMod p) : ZMod p := t * (t - 1) * (t - 2) / 6

theorem six_ne_zero (h3 : p ≠ 3) : (6 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod p
  have h3' : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.prime_three.eq_one_or_self_of_dvd p this) with h1 | h1
    · exact hp.out.one_lt.ne' h1
    · exact h3 h1
  rw [show (6 : ZMod p) = 2 * 3 by norm_num]
  exact mul_ne_zero h2 h3'

theorem C3_add (h3 : p ≠ 3) (t t' : ZMod p) :
    C3 p (t + t') = C3 p t + C3 p t' + t * tri p t' + tri p t * t' := by
  have h2 := two_ne_zero_zmod p
  have h6 := six_ne_zero h3
  simp only [C3, tri]
  field_simp
  ring

omit [Fact (p ≠ 2)] in
@[simp] theorem C3_zero : C3 p 0 = 0 := by simp [C3]

omit [Fact (p ≠ 2)] in
@[simp] theorem C3_one : C3 p 1 = 0 := by simp [C3]

omit [Fact (p ≠ 2)] in
@[simp] theorem tri_one : tri p 1 = 0 := by simp [tri]

/-! ### The families -/

/-- An automorphism of `PM` from a multiplicative map with a two-sided inverse. -/
def mkAut (f g : PM p → PM p) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) : PM p ≃* PM p where
  toFun := f
  invFun := g
  left_inv := hgf
  right_inv := hfg
  map_mul' := hmul

omit [Fact (p ≠ 2)] in
@[simp] theorem eAct_fst (e : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) :
    (eAct p e a).1 = a.1 := rfl

/-- `ρ₁^k`. -/
def tw1Fun (k : ZMod p) (x : PM p) : PM p := ⟨x.n + zEmb (k * x.a.1), x.a, x.e⟩

def tw1 (k : ZMod p) : PM p ≃* PM p :=
  mkAut (tw1Fun k) (tw1Fun (-k))
    (fun x y => PM.ext (by simp [tw1Fun, mul_add, zEmb_add]; abel) rfl rfl)
    (fun x => PM.ext (by simp [tw1Fun, add_assoc, ← zEmb_add]) rfl rfl)
    (fun x => PM.ext (by simp [tw1Fun, add_assoc, ← zEmb_add]) rfl rfl)

theorem tw1_apply (k : ZMod p) (x : PM p) : tw1 k x = ⟨x.n + zEmb (k * x.a.1), x.a, x.e⟩ := rfl

/-- `ρ₂^k`. -/
def tw2Fun (k : ZMod p) (x : PM p) : PM p := ⟨x.n + zEmb (k * x.e.2), x.a, x.e⟩

def tw2 (k : ZMod p) : PM p ≃* PM p :=
  mkAut (tw2Fun k) (tw2Fun (-k))
    (fun x y => PM.ext (by simp [tw2Fun, mul_add, zEmb_add]; abel) rfl rfl)
    (fun x => PM.ext (by simp [tw2Fun, add_assoc, ← zEmb_add]) rfl rfl)
    (fun x => PM.ext (by simp [tw2Fun, add_assoc, ← zEmb_add]) rfl rfl)

theorem tw2_apply (k : ZMod p) (x : PM p) : tw2 k x = ⟨x.n + zEmb (k * x.e.2), x.a, x.e⟩ := rfl

/-- `ρ₃^k`. -/
def tw3Fun (k : ZMod p) (x : PM p) : PM p := ⟨x.n, x.a + (0, 0, k * x.e.1), x.e⟩

def tw3 (k : ZMod p) : PM p ≃* PM p :=
  mkAut (tw3Fun k) (tw3Fun (-k))
    (fun x y => PM.ext rfl (by
      simp only [tw3Fun, mul_a, mul_e, eAct]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring) rfl)
    (fun x => PM.ext rfl (by simp only [tw3Fun]; rw [add_assoc]; simp) rfl)
    (fun x => PM.ext rfl (by simp only [tw3Fun]; rw [add_assoc]; simp) rfl)

theorem tw3_apply (k : ZMod p) (x : PM p) : tw3 k x = ⟨x.n, x.a + (0, 0, k * x.e.1), x.e⟩ := rfl

/-- `ρ₄^k`. -/
def f4Fun (k : ZMod p) (x : PM p) : PM p :=
  ⟨x.n, (x.a.1, x.a.2.1, x.a.2.2 + k * x.a.2.1), (x.e.1 + k * x.e.2, x.e.2)⟩

def f4 (k : ZMod p) : PM p ≃* PM p :=
  mkAut (f4Fun k) (f4Fun (-k))
    (fun x y => PM.ext rfl (by
      simp only [f4Fun, mul_a, mul_e, eAct]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring) (by
      simp only [f4Fun, mul_e]
      refine Prod.ext ?_ ?_ <;> simp <;> ring))
    (fun x => PM.ext rfl (by simp [f4Fun]) (by simp [f4Fun]))
    (fun x => PM.ext rfl (by simp [f4Fun]) (by simp [f4Fun]))

theorem f4_apply (k : ZMod p) (x : PM p) :
    f4 k x = ⟨x.n, (x.a.1, x.a.2.1, x.a.2.2 + k * x.a.2.1), (x.e.1 + k * x.e.2, x.e.2)⟩ := rfl

/-- `ρ₅^k`. -/
def f5Fun (k : ZMod p) (x : PM p) : PM p :=
  ⟨x.n, (x.a.1, x.a.2.1, x.a.2.2 + k * tri p x.a.1), (x.e.1 + k * x.a.1, x.e.2)⟩

def f5 (k : ZMod p) : PM p ≃* PM p :=
  mkAut (f5Fun k) (f5Fun (-k))
    (fun x y => PM.ext rfl (by
      simp only [f5Fun, mul_a, mul_e, eAct]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [tri_add] <;> ring) (by
      simp only [f5Fun, mul_e, mul_a]
      refine Prod.ext ?_ ?_ <;> simp <;> ring))
    (fun x => PM.ext rfl (by simp [f5Fun]) (by simp [f5Fun]))
    (fun x => PM.ext rfl (by simp [f5Fun]) (by simp [f5Fun]))

theorem f5_apply (k : ZMod p) (x : PM p) :
    f5 k x = ⟨x.n, (x.a.1, x.a.2.1, x.a.2.2 + k * tri p x.a.1), (x.e.1 + k * x.a.1, x.e.2)⟩ :=
  rfl

/-- `ρ₆^k`. -/
def f6Fun (k : ZMod p) (x : PM p) : PM p :=
  ⟨x.n - zEmb (k * x.e.1), (x.a.1 + k * x.e.2, x.a.2.1 + k * (tri p x.e.2 + x.e.1),
    x.a.2.2 + k * (C3 p x.e.2 + x.e.2 * x.e.1)), x.e⟩

theorem f6Fun_mul (k : ZMod p) (hk : p = 3 → k = 0) (x y : PM p) :
    f6Fun k (x * y) = f6Fun k x * f6Fun k y := by
  by_cases h3 : p = 3
  · have hk0 := hk h3
    subst hk0
    simp only [f6Fun, zero_mul, zEmb_zero, sub_zero, add_zero]
  refine PM.ext (by simp [f6Fun, mul_add, zEmb_add]; abel) ?_ rfl
  simp only [f6Fun, mul_a, mul_e, eAct, Prod.fst_add, Prod.snd_add, tri_add, C3_add h3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

def f6 (k : ZMod p) (hk : p = 3 → k = 0) : PM p ≃* PM p :=
  mkAut (f6Fun k) (f6Fun (-k)) (f6Fun_mul k hk)
    (fun x => PM.ext (by simp [f6Fun, sub_eq_add_neg, add_assoc, ← zEmb_add, ← zEmb_neg])
      (by simp [f6Fun]) rfl)
    (fun x => PM.ext (by simp [f6Fun, sub_eq_add_neg, add_assoc, ← zEmb_add, ← zEmb_neg])
      (by simp [f6Fun]) rfl)

theorem f6_apply (k : ZMod p) (hk : p = 3 → k = 0) (x : PM p) :
    f6 k hk x = ⟨x.n - zEmb (k * x.e.1), (x.a.1 + k * x.e.2, x.a.2.1 + k * (tri p x.e.2 + x.e.1),
      x.a.2.2 + k * (C3 p x.e.2 + x.e.2 * x.e.1)), x.e⟩ := rfl

/-! ### Inner automorphisms -/

theorem conj_inE (e : ZMod p × ZMod p) (x : PM p) :
    MulAut.conj (inE e) x = ⟨x.n, eAct p e x.a, x.e⟩ := by
  rw [MulAut.conj_apply]
  refine PM.ext (by simp [inE]) ?_ (by simp [inE])
  simp [inE, eAct_map_zero]

omit [Fact (p ≠ 2)] in
theorem dlt_zero_left (b : ZMod p × ZMod p × ZMod p) : dlt 0 b = 0 := by
  simp [dlt, tri]

omit [Fact (p ≠ 2)] in
theorem dlt_neg (e : ZMod p × ZMod p) (b : ZMod p × ZMod p × ZMod p) : dlt e (-b) = -dlt e b := by
  simp only [dlt]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp <;> ring

theorem conj_inA (b : ZMod p × ZMod p × ZMod p) (x : PM p) :
    MulAut.conj (inA b) x = ⟨x.n, x.a - dlt x.e b, x.e⟩ := by
  rw [MulAut.conj_apply]
  refine PM.ext (by simp [inA]) ?_ (by simp [inA])
  simp only [mul_a, inv_a, inA, mul_e, add_zero, neg_zero, eAct_eq_add_dlt, dlt_zero_left,
    dlt_neg]
  abel

/-! ### Peeling -/

section Peel

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p)) {ρ : PM p ≃* PM p}

include hζ in
/-- Every `ρ` with the shape of Lemma 7.2 becomes the identity after composing with explicit
automorphisms: `f5, f4, f6`, conjugation by `inE e` and `inA b`, then `tw3, tw1, tw2`. -/
theorem peel (h : Shape ζ ρ) :
    ∃ (k5 k4 k6 : ZMod p) (hk6 : p = 3 → k6 = 0) (e : ZMod p × ZMod p)
      (b : ZMod p × ZMod p × ZMod p) (k3 k1 k2 : ZMod p),
      ((((((((ρ.trans (f5 k5)).trans (f4 k4)).trans (f6 k6 hk6)).trans
        (MulAut.conj (inE e))).trans (MulAut.conj (inA b))).trans (tw3 k3)).trans
          (tw1 k1)).trans (tw2 k2)) = MulEquiv.refl (PM p) := by
  have : NeZero (p ^ gammaP p) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  -- the coordinates
  obtain ⟨X, hX⟩ : ∃ X, ρ w0M = X := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, ρ sM = S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, ρ tM = T := ⟨_, rfl⟩
  have hXe := h.Xe; have hXa := h.Xa; have hSe := h.Se; have hSa := h.Sa
  have hSa1 := h.Sa1; have hSn := h.Sn; have hTe := h.Te; have hXn := h.Xn
  have hTn := h.Tn; have hT3 := h.T3
  rw [hX] at hXe hXa hXn; rw [hS] at hSe hSa hSa1 hSn; rw [hT] at hSa1 hTe hTn hT3
  have hSn' : S.n = -zEmb T.a.1 := by
    have hz := hζ.pow_eq_one
    have e1 : ζ ^ (S.n + zEmb T.a.1).val = ζ ^ (0 : ZMod (p ^ gammaP p)).val := by
      rw [pow_val_add hz, pow_zEmb hz, ← hSa1, ZMod.val_zero, pow_zero]; exact hSn
    have := pow_val_inj hζ e1
    linear_combination this
  obtain ⟨hX', hXn'⟩ := exists_zEmb hXn
  obtain ⟨hT', hTn'⟩ := exists_zEmb hTn
  -- the exponents
  set k5 : ZMod p := -X.e.1
  set k4 : ZMod p := -(T.e.1 + k5 * T.a.1)
  set k6 : ZMod p := -T.a.1
  have hk6 : p = 3 → k6 = 0 := fun h3 => by simp [k6, hT3 h3]
  set τ : ZMod p := -X.a.2.1
  set x2 : ZMod p := X.a.2.2 + k4 * X.a.2.1
  set σ : ZMod p := -(x2 + τ * X.a.2.1 + tri p τ)
  set t2 : ZMod p := T.a.2.2 + k5 * tri p T.a.1 + k4 * T.a.2.1 + τ * T.a.2.1
  set b : ZMod p × ZMod p × ZMod p := (T.a.2.1, t2, 0)
  set k3 : ZMod p := -(S.a.2.2 + k4 * T.a.1 - T.a.2.1)
  refine ⟨k5, k4, k6, hk6, (σ, τ), b, k3, -hX', -hT', ?_⟩
  apply mulEquiv_ext_gens
  · -- `ā`
    simp only [MulEquiv.trans_apply]
    rw [h.a]
    simp only [f5_apply, f4_apply, f6_apply, conj_inE, conj_inA,
      tw3_apply, tw1_apply, tw2_apply, aM]
    refine PM.ext ?_ ?_ ?_ <;> simp [dlt, eAct, tri_zero]
  · -- `w̄₀`
    simp only [MulEquiv.trans_apply, hX, f5_apply, f4_apply, f6_apply, conj_inE, conj_inA,
      tw3_apply, tw1_apply, tw2_apply]
    refine PM.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    all_goals simp [w0M, inA, dlt, eAct, hXe, hXa, hXn', k5, k4, k6, τ, σ, x2, b, k3, tri_zero]
  · -- `s̄`
    simp only [MulEquiv.trans_apply, hS, f5_apply, f4_apply, f6_apply, conj_inE, conj_inA,
      tw3_apply, tw1_apply, tw2_apply]
    refine PM.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    all_goals simp [sM, inE, dlt, eAct, hSe, hSa, hSa1, hSn', zEmb_neg, k5, k4, k6, τ, σ, x2, b, k3,
      tri_zero]
  · -- `t̄`
    simp only [MulEquiv.trans_apply, hT, f5_apply, f4_apply, f6_apply, conj_inE, conj_inA,
      tw3_apply, tw1_apply, tw2_apply]
    refine PM.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    all_goals simp [tM, inE, dlt, eAct, hTe, hTn', k5, k4, k6, τ, σ, x2, t2, b, k3]

end Peel

end Adm

end OddIso

end
