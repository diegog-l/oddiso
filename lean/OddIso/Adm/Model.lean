module

public import OddIso.GroupQ
public import OddIso.XY

@[expose] public section

/-!
# M5: a concrete model of `P̄`

`P̄ = P/N ≅ ⟨ā⟩ × W₀` with `W₀ = A₀ ⋊ E`, `A₀ = R₃w̄ ≅ 𝔽_p³`, `E = ⟨s̄, t̄⟩ ≅ 𝔽_p²`.
`PM p` is this group in coordinates `(n, a, e) ∈ ℤ/p^β × 𝔽_p³ × 𝔽_p²`, with the product of
Lean's `P` (a left semidirect product):
`(n, a, e) (n', a', e') = (n + n', a + e·a', e + e')`, where `e·a = eAct p e a` is the action of
`s̄^i t̄^j` on the coordinates of `R₃`.

* `toPM : P →* PM` is onto with kernel `N`, so `eqPM : P̄ ≃* PM`;
* the representations `rhoU`, `rhoM` of `P̄` read through `eqPM` are given by explicit
  monomial formulas (`repM`, `rhoUM_apply`, `rhoMM_apply`): they depend only on the
  coordinates.
-/

noncomputable section

namespace OddIso

namespace Adm

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### The action of `E` on `A₀` -/

theorem tri_add (x y : ZMod p) : tri p (x + y) = tri p x + tri p y + x * y := by
  have h2 := two_ne_zero_zmod p
  simp only [tri]; field_simp; ring

omit [Fact (p ≠ 2)] in
theorem tri_zero : tri p 0 = 0 := by simp [tri]

theorem tri_neg (x : ZMod p) : tri p (-x) = -tri p x + x * x := by
  have h := tri_add p x (-x)
  rw [add_neg_cancel, tri_zero] at h
  linear_combination -h

omit [Fact (p ≠ 2)] in
theorem eAct_zero (a : ZMod p × ZMod p × ZMod p) : eAct p 0 a = a := by
  simp [eAct, tri_zero]

theorem eAct_add (e e' : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) :
    eAct p (e + e') a = eAct p e (eAct p e' a) := by
  simp only [eAct, Prod.fst_add, Prod.snd_add, tri_add, Prod.mk.injEq]
  refine ⟨trivial, by ring, by ring⟩

omit [Fact (p ≠ 2)] in
theorem eAct_map_add (e : ZMod p × ZMod p) (a b : ZMod p × ZMod p × ZMod p) :
    eAct p e (a + b) = eAct p e a + eAct p e b := by
  simp only [eAct, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨trivial, by ring, by ring⟩

omit [Fact (p ≠ 2)] in
theorem eAct_map_neg (e : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) :
    eAct p e (-a) = -eAct p e a := by
  simp only [eAct, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, Prod.mk.injEq]
  refine ⟨trivial, by ring, by ring⟩

omit [Fact (p ≠ 2)] in
theorem eAct_map_zero (e : ZMod p × ZMod p) : eAct p e 0 = 0 := by
  simp [eAct]

/-! ### The group `PM` -/

/-- `P̄` in coordinates: `ā^n · α · s̄^i t̄^j` (Lean product), `α = a₀w̄ + a₁Tw̄ + a₂T²w̄`. -/
@[ext] structure PM where
  n : ZMod (p ^ gammaP p)
  a : ZMod p × ZMod p × ZMod p
  e : ZMod p × ZMod p

instance : Group (PM p) where
  mul x y := ⟨x.n + y.n, x.a + eAct p x.e y.a, x.e + y.e⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.n, -eAct p (-x.e) x.a, -x.e⟩
  mul_assoc x y z := by
    refine PM.ext (add_assoc _ _ _) ?_ (add_assoc _ _ _)
    show x.a + eAct p x.e y.a + eAct p (x.e + y.e) z.a = x.a + eAct p x.e (y.a + eAct p y.e z.a)
    rw [eAct_add, eAct_map_add, add_assoc]
  one_mul x := by
    refine PM.ext (zero_add _) ?_ (zero_add _)
    show 0 + eAct p 0 x.a = x.a
    rw [eAct_zero, zero_add]
  mul_one x := by
    refine PM.ext (add_zero _) ?_ (add_zero _)
    show x.a + eAct p x.e 0 = x.a
    rw [eAct_map_zero, add_zero]
  inv_mul_cancel x := by
    refine PM.ext (neg_add_cancel _) ?_ (neg_add_cancel _)
    show -eAct p (-x.e) x.a + eAct p (-x.e) x.a = 0
    rw [neg_add_cancel]

variable {p}

@[simp] theorem mul_n (x y : PM p) : (x * y).n = x.n + y.n := rfl
@[simp] theorem mul_a (x y : PM p) : (x * y).a = x.a + eAct p x.e y.a := rfl
@[simp] theorem mul_e (x y : PM p) : (x * y).e = x.e + y.e := rfl
@[simp] theorem one_n : (1 : PM p).n = 0 := rfl
@[simp] theorem one_a : (1 : PM p).a = 0 := rfl
@[simp] theorem one_e : (1 : PM p).e = 0 := rfl
@[simp] theorem inv_n (x : PM p) : x⁻¹.n = -x.n := rfl
@[simp] theorem inv_a (x : PM p) : x⁻¹.a = -eAct p (-x.e) x.a := rfl
@[simp] theorem inv_e (x : PM p) : x⁻¹.e = -x.e := rfl

variable (p)

/-- `PM` as a product of finite types. -/
def equivTuple : PM p ≃ ZMod (p ^ gammaP p) × (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p) where
  toFun x := (x.n, x.a, x.e)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (PM p) := Fintype.ofEquiv _ (equivTuple p).symm

instance : Finite (PM p) := inferInstance

omit hp [Fact (p ≠ 2)] in
theorem card_PM : Nat.card (PM p) = p ^ gammaP p * p ^ 5 := by
  rw [Nat.card_congr (equivTuple p)]
  simp only [Nat.card_prod, Nat.card_zmod]
  ring

/-! ### `P → PM` -/

/-- The coordinates of `x ∈ P` (`a`-exponent, `w`-coordinates, `E`-part). -/
def toPM : P p →* PM p where
  toFun x := ⟨(Multiplicative.toAdd x.right).1, wco p (Multiplicative.toAdd x.left).2.2,
    eC p x.right⟩
  map_one' := by
    refine PM.ext rfl ?_ (eC_one p)
    show wco p 0 = 0
    exact map_zero _
  map_mul' x y := by
    refine PM.ext rfl ?_ (eC_mul p _ _)
    show wco p ((Multiplicative.toAdd x.left).2.2 +
      (actEnd p x.right (Multiplicative.toAdd y.left)).2.2) = _
    rw [map_add, wco_actEnd]
    rfl

theorem toPM_n (x : P p) : (toPM p x).n = (Multiplicative.toAdd x.right).1 := rfl
theorem toPM_a (x : P p) : (toPM p x).a = wco p (Multiplicative.toAdd x.left).2.2 := rfl
theorem toPM_e (x : P p) : (toPM p x).e = eC p x.right := rfl

theorem toPM_surjective : Function.Surjective (toPM p) := by
  intro g
  refine ⟨⟨Multiplicative.ofAdd (0, 0, Ideal.Quotient.mk _ (Polynomial.C g.a.1 +
      Polynomial.C g.a.2.1 * Polynomial.X + Polynomial.C g.a.2.2 * Polynomial.X ^ 2)),
    Multiplicative.ofAdd (g.n, g.e.1, ((g.e.2.val : ℕ) : ZMod (p ^ tauP p)))⟩, ?_⟩
  refine PM.ext rfl ?_ ?_
  · show wco p (Ideal.Quotient.mk _ _) = g.a
    rw [wco_mk]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
  · show (g.e.1, redTau p ((g.e.2.val : ℕ) : ZMod (p ^ tauP p))) = g.e
    rw [map_natCast, ZMod.natCast_zmod_val]

theorem ker_toPM : (toPM p).ker = N p := by
  ext x
  rw [MonoidHom.mem_ker, mem_N]
  constructor
  · intro h
    have hn : (Multiplicative.toAdd x.right).1 = 0 := congrArg PM.n h
    have ha : wco p (Multiplicative.toAdd x.left).2.2 = 0 := congrArg PM.a h
    have he : eC p x.right = 0 := congrArg PM.e h
    exact ⟨congrArg Multiplicative.ofAdd (wco_eq_zero ha), hn, congrArg Prod.fst he,
      congrArg Prod.snd he⟩
  · rintro ⟨h1, h2a, h2b, h2c⟩
    have hw : (Multiplicative.toAdd x.left).2.2 = 0 := congrArg Multiplicative.toAdd h1
    refine PM.ext h2a ?_ (Prod.ext h2b h2c)
    show wco p _ = 0
    rw [hw, map_zero]

/-- `P̄ ≅ PM`. -/
def eqPM : Pbar p ≃* PM p :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toPM p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toPM_surjective p))

theorem eqPM_mk (x : P p) : eqPM p (x : Pbar p) = toPM p x := rfl

theorem eqPM_symm_toPM (x : P p) : (eqPM p).symm (toPM p x) = (x : Pbar p) := by
  rw [← eqPM_mk, MulEquiv.symm_apply_apply]

/-! ### Named elements -/

variable {p}

/-- `ā`. -/
def aM : PM p := ⟨1, 0, 0⟩
/-- `α ∈ A₀`. -/
def inA (a : ZMod p × ZMod p × ZMod p) : PM p := ⟨0, a, 0⟩
/-- `s̄^i t̄^j`. -/
def inE (e : ZMod p × ZMod p) : PM p := ⟨0, 0, e⟩

/-- `w̄₀ = w̄`, `w̄₁ = Tw̄`, `v̄ = T²w̄`, `s̄`, `t̄`. -/
def w0M : PM p := inA (1, 0, 0)
def w1M : PM p := inA (0, 1, 0)
def vM : PM p := inA (0, 0, 1)
def sM : PM p := inE (1, 0)
def tM : PM p := inE (0, 1)

theorem eqPM_a : eqPM p (a p : Pbar p) = aM := by
  rw [eqPM_mk]
  refine PM.ext rfl ?_ ?_
  · show wco p 0 = 0; exact map_zero _
  · exact Prod.ext rfl (map_zero _)

theorem eqPM_s : eqPM p (s p : Pbar p) = sM := by
  rw [eqPM_mk]
  refine PM.ext rfl ?_ ?_
  · show wco p 0 = 0; exact map_zero _
  · exact Prod.ext rfl (map_zero _)

theorem eqPM_t : eqPM p (t p : Pbar p) = tM := by
  rw [eqPM_mk]
  refine PM.ext rfl ?_ ?_
  · show wco p 0 = 0; exact map_zero _
  · exact Prod.ext rfl (map_one _)

theorem eqPM_v : eqPM p (v p : Pbar p) = vM := by
  rw [eqPM_mk]
  refine PM.ext rfl ?_ ?_
  · show wco p (T p 3 ^ 2) = (0, 0, 1)
    rw [T, ← map_pow, wco_mk]
    simp [Polynomial.coeff_X_pow]
  · show eC p 1 = 0; exact eC_one p

/-- Every element is `ā^n · α · e` (Lean product). -/
theorem eq_mul (x : PM p) : x = (⟨x.n, 0, 0⟩ : PM p) * inA x.a * inE x.e := by
  refine PM.ext ?_ ?_ ?_
  · show x.n = x.n + 0 + 0; simp
  · show x.a = 0 + eAct p 0 x.a + eAct p (0 + 0) 0
    simp [eAct_zero, eAct_map_zero]
  · show x.e = 0 + 0 + x.e; simp

/-! ### The monomial representations in coordinates -/

section Rep

variable {K : Type} [Field K] {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι) (ζ : K)

/-- The coefficient of `g ∈ PM` on the basis vector it sends to `e_y`. -/
def coefM (g : PM p) (y : ι) : K := ζ ^ (Dm.n * g.n.val) * omg p ζ ^ (Dm.wt y g.a).val

/-- The monomial action in coordinates: `(g · f)(y) = coef(g, y) f(y - shift(g))`. -/
def repM (g : PM p) (f : ι → K) : ι → K := fun y => coefM Dm ζ g y * f (y - Dm.shift g.e)

omit [Fact (p ≠ 2)] in
theorem repM_apply (g : PM p) (f : ι → K) (y : ι) :
    repM Dm ζ g f y = coefM Dm ζ g y * f (y - Dm.shift g.e) := rfl

theorem monoRepBar_eqPM {ζ : K} (hζ : ζ ^ p ^ gammaP p = 1) (g : PM p) (f : ι → K) :
    monoRepBar Dm hζ ((eqPM p).symm g) f = repM Dm ζ g f := by
  obtain ⟨x, rfl⟩ := toPM_surjective p g
  rw [eqPM_symm_toPM, monoRepBar_mk]
  rfl

end Rep

section RepQ

variable {K : Type} [Field K] (D : QParams p K)

/-- `rhoU` on `PM`. -/
def rhoUM : Representation K (PM p) (UQ p K) := (rhoU D).comp (eqPM p).symm.toMonoidHom

/-- `rhoM` on `PM`. -/
def rhoMM : Representation K (PM p) (MQ p K) := (rhoM D).comp (eqPM p).symm.toMonoidHom

theorem rhoUM_apply (g : PM p) (u : UQ p K) :
    rhoUM D g u = (repM (dU p) D.ζ g u.1, repM (dV p 1 1) D.ζ g u.2) := by
  show (monoRepBar (dU p) D.hζ ((eqPM p).symm g) u.1,
    monoRepBar (dV p 1 1) D.hζ ((eqPM p).symm g) u.2) = _
  rw [monoRepBar_eqPM, monoRepBar_eqPM]

theorem rhoMM_apply (g : PM p) (x : MQ p K) :
    rhoMM D g x = (repM (dV p 1 2) D.ζ g x.1, repM (dV p 2 2) D.ζ g x.2) := by
  show (monoRepBar (dV p 1 2) D.hζ ((eqPM p).symm g) x.1,
    monoRepBar (dV p 2 2) D.hζ ((eqPM p).symm g) x.2) = _
  rw [monoRepBar_eqPM, monoRepBar_eqPM]

/-- The action of `PM` on `Q`. -/
def actM : PM p →* MulAut (Q D) := (actQ D).comp (eqPM p).symm.toMonoidHom

theorem actM_apply (g : PM p) (x : Q D) : actM D g x = ⟨rhoUM D g x.u, rhoMM D g x.x⟩ := rfl

/-- Admissibility can be checked on the model: it suffices that every `ρ ∈ Aut(PM)` for which
some `α ∈ Aut(Q)` satisfies `α(g · x) = ρ(g) · α(x)` is inner (`abar_iff`). -/
theorem admissible_of_PM [Finite K] {q b : ℕ} [Fact q.Prime] (hQ : Nat.card (Q D) = q ^ b)
    (hpq : p ≠ q)
    (h : ∀ (ρ : PM p ≃* PM p) (α : Q D ≃* Q D),
      (∀ (g : PM p) (x : Q D), α (actM D g x) = actM D (ρ g) (α x)) →
        ∃ g : PM p, ρ = MulAut.conj g) :
    Admissible p (actQ D) := by
  intro ρ hρ
  obtain ⟨α, hα⟩ := (XY.abar_iff p (actQ D) hQ hpq ρ).1 hρ
  let ρM : PM p ≃* PM p := ((eqPM p).symm.trans ρ).trans (eqPM p)
  obtain ⟨g, hg⟩ := h ρM α fun g x => by
    have := hα ((eqPM p).symm g) x
    simpa [actM, ρM] using this
  refine ⟨(eqPM p).symm g, MulEquiv.ext fun x => ?_⟩
  have := congrArg (fun r : PM p ≃* PM p => (eqPM p).symm (r (eqPM p x))) hg
  simp only [ρM, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulAut.conj_apply, map_mul, map_inv] at this
  simpa [MulAut.conj_apply] using this

end RepQ

end Adm

end OddIso

end
