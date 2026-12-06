module

public import OddIso.GroupP3

@[expose] public section

/-!
# Subsection 6.2: explicit models of the modules (Lemma 6.2, `lem:models`)

The modules `U` and `V_c` of Lemma 6.2 are monomial: `P` (through `P̄ = P/N`) permutes the
basis vectors up to scalars. We encode a vector by its coordinate function `ι → K`
(`ι = 𝔽_p` for `U`, `ι = 𝔽_p²` for `V_c`), and the action by an explicit formula
(`monoRep`), from three data:

* `shift : 𝔽_p² →+ ι`, the translation of the basis by `s̄^i t̄^j`;
* `wt : ι → 𝔽_p³ →+ 𝔽_p`, the `A₀`-weight of each basis vector, `e_x α = ω^{wt x α} e_x`
  (`α = (a₀, a₁, a₂) ∈ A₀ = R₃ w̄`);
* `n`, with `ā` acting as `ζ^n`.

The compatibility condition `wt (x + shift e) (e • α) = wt x α` makes this a representation.

Lean's `P` is the opposite of the paper's group (`GroupP.lean`), so the paper's right modules
are Lean's left modules: `monoRep g` is the paper's `v ↦ v g`. Concretely, Lean's element
`(α, c)` of `Ã ⋊ C` is the paper's `cα`.
-/

noncomputable section

namespace OddIso

open Polynomial

variable (p : ℕ) [hp : Fact p.Prime] [GammaP p]

/-! ### Coefficients in `R_n` -/

/-- The coefficient of `T^j` in `R_n = 𝔽_p[T]/(T^n)`, for `j < n`. -/
def coeffR (n j : ℕ) (hj : j < n) : R p n →+ ZMod p :=
  QuotientAddGroup.lift (Ideal.span {(X : (ZMod p)[X]) ^ n}).toAddSubgroup
    (lcoeff (ZMod p) j).toAddMonoidHom (by
      intro f hf
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      simp [coeff_mul_X_pow', not_le.2 hj])

theorem coeffR_mk (n j : ℕ) (hj : j < n) (f : (ZMod p)[X]) :
    coeffR p n j hj (Ideal.Quotient.mk _ f) = f.coeff j := rfl

/-- The coordinates `(a₀, a₁, a₂)` of `γ = a₀ + a₁T + a₂T² ∈ R₃`. -/
def wco : R p 3 →+ ZMod p × ZMod p × ZMod p :=
  (coeffR p 3 0 (by norm_num)).prod ((coeffR p 3 1 (by norm_num)).prod (coeffR p 3 2 (by norm_num)))

theorem wco_mk (f : (ZMod p)[X]) :
    wco p (Ideal.Quotient.mk _ f) = (f.coeff 0, f.coeff 1, f.coeff 2) := rfl

theorem coeff_one_add_X_sq_pow' (S n : ℕ) :
    ((1 + X ^ 2 : (ZMod p)[X]) ^ S).coeff n = if 2 ∣ n then ((S.choose (n / 2) : ℕ) : ZMod p) else 0 := by
  have he : (1 + X ^ 2 : (ZMod p)[X]) ^ S = expand (ZMod p) 2 ((1 + X) ^ S) := by
    simp [map_pow]
  rw [he, coeff_expand (by norm_num), coeff_one_add_X_pow]

/-- The binomial `t(t-1)/2` in `𝔽_p`. -/
def tri (t : ZMod p) : ZMod p := t * (t - 1) / 2

/-- The action of `s̄^i t̄^j` (`e = (i, j)`) on the coordinates of `R₃`: multiplication by
`(1 + T²)^i (1 + T)^j ≡ 1 + jT + (j(j-1)/2 + i)T² (mod T³)`. -/
def eAct (e : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (a.1, a.2.1 + e.2 * a.1, a.2.2 + e.2 * a.2.1 + (tri p e.2 + e.1) * a.1)

/-- The `E`-part `(i, j) ∈ 𝔽_p²` of `c = a^* s^i t^j ∈ C` (with `j` reduced mod `p`). -/
def eC (c : C p) : ZMod p × ZMod p := ((Multiplicative.toAdd c).2.1, redTau p (Multiplicative.toAdd c).2.2)

theorem eC_mul (c d : C p) : eC p (c * d) = eC p c + eC p d := by
  simp [eC, map_add]

theorem eC_one : eC p 1 = 0 := by simp [eC]

theorem redTau_natCast_val (k : ZMod (p ^ tauP p)) : ((k.val : ℕ) : ZMod p) = redTau p k := by
  rw [redTau, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem choose_two_cast (T : ℕ) [Fact (p ≠ 2)] : ((T.choose 2 : ℕ) : ZMod p) = tri p T := by
  rw [tri, eq_div_iff (two_ne_zero_zmod p)]
  rcases T with _ | T
  · simp
  · have h : (T + 1).choose 2 * 2 = (T + 1) * T := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (T + 1) |>.two_dvd)
    have h' := congrArg (Nat.cast : ℕ → ZMod p) h
    push_cast at h'
    rw [h']; push_cast; ring

variable [Fact (p ≠ 2)]

/-- How `C` acts on the coordinates of the `w`-component. -/
theorem wco_actEnd (c : C p) (α : At p) :
    wco p (actEnd p c α).2.2 = eAct p (eC p c) (wco p α.2.2) := by
  rw [wc_actEnd]
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective α.2.2
  rw [← hg]
  change wco p (Ideal.Quotient.mk _ (_ * g)) = _
  rw [wco_mk, wco_mk]
  set S := (Multiplicative.toAdd c).2.1.val
  set T := (Multiplicative.toAdd c).2.2.val
  have hS : ((S : ℕ) : ZMod p) = (Multiplicative.toAdd c).2.1 := ZMod.natCast_zmod_val _
  have hT : ((T : ℕ) : ZMod p) = (eC p c).2 := redTau_natCast_val p _
  have hS' : (eC p c).1 = (Multiplicative.toAdd c).2.1 := rfl
  simp only [eAct, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, coeff_one_add_X_sq_pow', coeff_one_add_X_pow]
  simp only [Nat.dvd_zero, ↓reduceIte, Nat.zero_div, Nat.choose_zero_right, Nat.cast_one,
    Nat.reduceSub, Nat.reduceDiv, Nat.choose_one_right, mul_one, one_mul, zero_mul, add_zero,
    show ¬ (2 ∣ 1) by norm_num, show (2 ∣ 2) from dvd_refl 2]
  simp only [choose_two_cast, hS, hT, hS']

/-! ### Roots of unity -/

variable {K : Type} [Field K]

/-- `ω = ζ^(p^(β-1))`. -/
def omg (ζ : K) : K := ζ ^ p ^ (gammaP p - 1)

omit hp [Fact (p ≠ 2)] in
theorem omg_pow_p {ζ : K} (hζ : ζ ^ p ^ gammaP p = 1) : omg p ζ ^ p = 1 := by
  rw [omg, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (gammaP_pos p), hζ]

/-! ### Monomial modules -/

/-- The data of a monomial `kP̄`-module with basis indexed by `ι` (see the module docstring). -/
structure MonoData (ι : Type) [AddCommGroup ι] where
  /-- the translation of the basis by `s̄^i t̄^j` -/
  shift : ZMod p × ZMod p →+ ι
  /-- the `A₀`-weight of the basis vector `e_x` -/
  wt : ι → ZMod p × ZMod p × ZMod p →+ ZMod p
  /-- `ā` acts as `ζ^n` -/
  n : ℕ
  compat : ∀ x e a, wt (x + shift e) (eAct p e a) = wt x a

variable {p}
variable {ι : Type} [AddCommGroup ι] (D : MonoData p ι) (ζ : K)

/-- The scalar by which `g ∈ P` multiplies the basis vector it sends to `e_y`. -/
def monoCoef (g : P p) (y : ι) : K :=
  ζ ^ (D.n * (Multiplicative.toAdd g.right).1.val) *
    omg p ζ ^ (D.wt y (wco p (Multiplicative.toAdd g.left).2.2)).val

/-- The action of `g ∈ P` on coordinate functions: `g · e_x = c e_{x + δ}` becomes
`(g · f)(y) = c f(y - δ)`. -/
def monoFun (g : P p) : (ι → K) →ₗ[K] (ι → K) where
  toFun f y := monoCoef D ζ g y * f (y - D.shift (eC p g.right))
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' r f := by ext y; simp; ring

theorem monoFun_apply (g : P p) (f : ι → K) (y : ι) :
    monoFun D ζ g f y = monoCoef D ζ g y * f (y - D.shift (eC p g.right)) := rfl

variable {ζ}

theorem monoCoef_mul (hζ : ζ ^ p ^ gammaP p = 1) (g h : P p) (y : ι) :
    monoCoef D ζ (g * h) y = monoCoef D ζ g y * monoCoef D ζ h (y - D.shift (eC p g.right)) := by
  have hz : (ζ ^ D.n) ^ p ^ gammaP p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hw := omg_pow_p p hζ
  simp only [monoCoef, pow_mul]
  have e1 : (Multiplicative.toAdd (g * h).right).1 =
      (Multiplicative.toAdd g.right).1 + (Multiplicative.toAdd h.right).1 := rfl
  have e2 : (Multiplicative.toAdd (g * h).left).2.2 =
      (Multiplicative.toAdd g.left).2.2 + (actEnd p g.right (Multiplicative.toAdd h.left)).2.2 := rfl
  have e3 : D.wt y (wco p (actEnd p g.right (Multiplicative.toAdd h.left)).2.2) =
      D.wt (y - D.shift (eC p g.right)) (wco p (Multiplicative.toAdd h.left).2.2) := by
    rw [wco_actEnd, ← D.compat (y - D.shift (eC p g.right)) (eC p g.right), sub_add_cancel]
  rw [e1, e2, map_add, map_add, pow_val_add hz, pow_val_add hw, e3]
  ring

/-- The monomial representation of `P`. -/
def monoRep (hζ : ζ ^ p ^ gammaP p = 1) : Representation K (P p) (ι → K) where
  toFun := monoFun D ζ
  map_one' := by
    ext f y
    simp [monoFun_apply, monoCoef, eC_one]
  map_mul' g h := by
    ext f y
    simp only [mul_apply_eq_comp, monoFun_apply, monoCoef_mul D hζ]
    have : eC p (g * h).right = eC p g.right + eC p h.right := eC_mul p _ _
    rw [this, map_add, sub_add_eq_sub_sub]
    ring

theorem monoRep_apply (hζ : ζ ^ p ^ gammaP p = 1) (g : P p) (f : ι → K) (y : ι) :
    monoRep D hζ g f y = monoCoef D ζ g y * f (y - D.shift (eC p g.right)) := rfl

theorem N_le_ker_monoRep (hζ : ζ ^ p ^ gammaP p = 1) : N p ≤ (monoRep D hζ).ker := by
  intro x hx
  rw [mem_N] at hx
  obtain ⟨h1, h2a, h2b, h2c⟩ := hx
  have hw : (Multiplicative.toAdd x.left).2.2 = 0 := congrArg Multiplicative.toAdd h1
  have he : eC p x.right = 0 := Prod.ext h2b h2c
  rw [MonoidHom.mem_ker]
  ext f y
  simp [monoRep_apply, monoCoef, hw, he, h2a]

/-- The monomial representation of `P̄ = P/N`. -/
def monoRepBar (hζ : ζ ^ p ^ gammaP p = 1) : Representation K (Pbar p) (ι → K) :=
  QuotientGroup.lift (N p) (monoRep D hζ) (N_le_ker_monoRep D hζ)

theorem monoRepBar_mk (hζ : ζ ^ p ^ gammaP p = 1) (g : P p) :
    monoRepBar D hζ (g : Pbar p) = monoRep D hζ g := rfl

/-! ### The models `U` and `V_c` (Lemma 6.2) -/

section Models

variable (p)

/-- `B(j) = j(j+1)/2 = binom(j+1, 2)` on `𝔽_p`. -/
def Bf (j : ZMod p) : ZMod p := j * (j + 1) / 2

/-- `ℓ_{ij}(α) = a₂ - j a₁ + (B(j) - i) a₀`. -/
def ell (x : ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p →+ ZMod p :=
  AddMonoidHom.mk' (fun a => a.2.2 - x.2 * a.2.1 + (Bf p x.2 - x.1) * a.1) (by
    intro a b; simp only [Prod.fst_add, Prod.snd_add]; ring)

omit [Fact (p ≠ 2)] in
theorem ell_apply (x : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) :
    ell p x a = a.2.2 - x.2 * a.2.1 + (Bf p x.2 - x.1) * a.1 := rfl

/-- The model `U` of Lemma 6.2(a), with `ā` acting as `ζ`: basis `(u_m)_{m ∈ 𝔽_p}`,
`u_m α = ω^{a₁ - m a₀} u_m`, `u_m s̄ = u_m`, `u_m t̄ = u_{m+1}`. -/
def dU : MonoData p (ZMod p) where
  shift := AddMonoidHom.snd _ _
  wt m := AddMonoidHom.mk' (fun a => a.2.1 - m * a.1) (by
    intro a b; simp only [Prod.fst_add, Prod.snd_add]; ring)
  n := 1
  compat x e a := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_snd, eAct]; ring

/-- The model `V_c[n]` of Lemma 6.2(b), with `ā` acting as `ζ^n`: basis `(e_{ij})`,
`e_{ij} α = ω^{c ℓ_{ij}(α)} e_{ij}`, `e_{ij} s̄ = e_{i+1,j}`, `e_{ij} t̄ = e_{i,j+1}`. -/
def dV (c : ZMod p) (n : ℕ) : MonoData p (ZMod p × ZMod p) where
  shift := AddMonoidHom.id _
  wt x := c • ell p x
  n := n
  compat x e a := by
    have h2 := two_ne_zero_zmod p
    simp only [AddMonoidHom.smul_apply, ell_apply, AddMonoidHom.id_apply, eAct, Prod.fst_add,
      Prod.snd_add, smul_eq_mul, Bf, tri]
    field_simp
    ring

omit [Fact (p ≠ 2)] in
theorem dU_wt (m : ZMod p) (a : ZMod p × ZMod p × ZMod p) : (dU p).wt m a = a.2.1 - m * a.1 := rfl
theorem dV_wt (c : ZMod p) (n : ℕ) (x : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) :
    (dV p c n).wt x a = c * ell p x a := rfl

end Models

/-! ### Products of monomial coefficients -/

variable {ι₁ ι₂ ι₃ : Type} [AddCommGroup ι₁] [AddCommGroup ι₂] [AddCommGroup ι₃]

/-- If the weights and the `ā`-exponents add up, so do the coefficients. -/
theorem monoCoef_mul_eq (hζ : ζ ^ p ^ gammaP p = 1) (D₁ : MonoData p ι₁) (D₂ : MonoData p ι₂)
    (D₃ : MonoData p ι₃) (g : P p) (x₁ : ι₁) (x₂ : ι₂) (x₃ : ι₃) (hn : D₃.n = D₁.n + D₂.n)
    (hw : ∀ a, D₃.wt x₃ a = D₁.wt x₁ a + D₂.wt x₂ a) :
    monoCoef D₁ ζ g x₁ * monoCoef D₂ ζ g x₂ = monoCoef D₃ ζ g x₃ := by
  have hw' := omg_pow_p p hζ
  simp only [monoCoef, hw, pow_val_add hw', hn, add_mul, pow_add]
  ring

/-! ### The maps `π_φ` and `σ_Φ` (Subsection 6.2) -/

section Maps

variable (p) (K)

/-- `π_φ(u_m ⊗ e_{ij}) = φ(m - j) e_{i+m-j, j-1}`, as a bilinear map `U₁ × U₂ → T₁` on
coordinates: `π_φ(f₁, f₂)(i', j') = ∑_m φ(m - j' - 1) f₁(m) f₂(i' - m + j' + 1, j' + 1)`. -/
def piMap (φ : ZMod p → K) :
    (ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) :=
  LinearMap.mk₂ K (fun f₁ f₂ y => ∑ m, φ (m - y.2 - 1) * f₁ m * f₂ (y.1 - m + y.2 + 1, y.2 + 1))
    (by
      intro f f' g; ext y
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro r f g; ext y
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro f g g'; ext y
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro r f g; ext y
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

omit [Fact (p ≠ 2)] in
theorem piMap_apply (φ : ZMod p → K) (f₁ : ZMod p → K) (f₂ : ZMod p × ZMod p → K)
    (y : ZMod p × ZMod p) :
    piMap p K φ f₁ f₂ y = ∑ m, φ (m - y.2 - 1) * f₁ m * f₂ (y.1 - m + y.2 + 1, y.2 + 1) := rfl

/-- `σ_Φ(e_{ij} ∧ e_{kl})` lies on the target index `y = ((i + k)/2 - (j - l)²/8, (j + l)/2)`.
Solving for the first factor's index `(i, j)` in terms of `y` and the difference
`ab = (i - k, j - l)` gives `xp y ab`; `xm y ab` is `(k, l)`. -/
def xp (y ab : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (y.1 + ab.2 ^ 2 / 8 + ab.1 / 2, y.2 + ab.2 / 2)

/-- The second index `(k, l)`. -/
def xm (y ab : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (y.1 + ab.2 ^ 2 / 8 - ab.1 / 2, y.2 - ab.2 / 2)

/-- `σ_Φ(e_{ij} ∧ e_{kl}) = Φ(i - k, j - l) e'_{(i+k)/2 - (j-l)²/8, (j+l)/2}`, as a bilinear map
`U₂ × U₂ → T₂` on coordinates. It is alternating when `Φ` is odd (`sigmaMap_self`). -/
def sigmaMap (Φ : ZMod p × ZMod p → K) :
    (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) →ₗ[K] (ZMod p × ZMod p → K) :=
  LinearMap.mk₂ K (fun f f' y => ∑ ab, Φ ab * f (xp p y ab) * f' (xm p y ab))
    (by
      intro f f' g; ext y
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro r f g; ext y
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro f g g'; ext y
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro r f g; ext y
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

omit [Fact (p ≠ 2)] in
theorem sigmaMap_apply (Φ : ZMod p × ZMod p → K) (f f' : ZMod p × ZMod p → K)
    (y : ZMod p × ZMod p) :
    sigmaMap p K Φ f f' y = ∑ ab, Φ ab * f (xp p y ab) * f' (xm p y ab) := rfl

omit [Fact (p ≠ 2)] in
theorem xp_neg (y ab : ZMod p × ZMod p) : xp p y (-ab) = xm p y ab := by
  simp only [xp, xm, Prod.fst_neg, Prod.snd_neg, neg_sq]; congr 1 <;> ring

omit [Fact (p ≠ 2)] in
theorem xm_neg (y ab : ZMod p × ZMod p) : xm p y (-ab) = xp p y ab := by
  simp only [xp, xm, Prod.fst_neg, Prod.snd_neg, neg_sq]; congr 1 <;> ring

omit [Fact (p ≠ 2)] in
/-- `σ_Φ` is alternating if `Φ` is odd. -/
theorem sigmaMap_self (h2 : (2 : K) ≠ 0) {Φ : ZMod p × ZMod p → K} (hΦ : ∀ ab, Φ (-ab) = -Φ ab)
    (f : ZMod p × ZMod p → K) : sigmaMap p K Φ f f = 0 := by
  ext y
  rw [sigmaMap_apply, Pi.zero_apply]
  have hS : ∑ ab, Φ ab * f (xp p y ab) * f (xm p y ab) =
      -∑ ab, Φ ab * f (xp p y ab) * f (xm p y ab) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg _)]
    simp only [Equiv.neg_apply, hΦ, xp_neg, xm_neg, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have : (2 : K) * ∑ ab, Φ ab * f (xp p y ab) * f (xm p y ab) = 0 := by linear_combination hS
  exact (mul_eq_zero.1 this).resolve_left h2

end Maps

/-! ### Equivariance of `π_φ` and `σ_Φ` (the converse half of Lemma 6.3) -/

theorem Bf_succ (j : ZMod p) : Bf p (j + 1) = Bf p j + (j + 1) := by
  have h2 := two_ne_zero_zmod p
  simp only [Bf]; field_simp; ring

theorem piMap_equivariant (hζ : ζ ^ p ^ gammaP p = 1) (φ : ZMod p → K) (g : P p)
    (f₁ : ZMod p → K) (f₂ : ZMod p × ZMod p → K) :
    piMap p K φ (monoRep (dU p) hζ g f₁) (monoRep (dV p 1 1) hζ g f₂) =
      monoRep (dV p 1 2) hζ g (piMap p K φ f₁ f₂) := by
  ext y
  have hsU : (dU p).shift (eC p g.right) = (eC p g.right).2 := rfl
  have hsV : ∀ c n, (dV p c n).shift (eC p g.right) = eC p g.right := fun _ _ => rfl
  rw [monoRep_apply, piMap_apply, piMap_apply, hsV, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight (eC p g.right).2)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Equiv.subRight_apply, monoRep_apply, hsU, hsV]
  have hc := monoCoef_mul_eq hζ (dU p) (dV p 1 1) (dV p 1 2) g m (y.1 - m + y.2 + 1, y.2 + 1) y
    (by rfl) (fun a => by
      simp only [dU_wt, dV_wt, ell_apply, one_mul, Bf_succ]; ring)
  have e1 : m - (eC p g.right).2 - (y - eC p g.right).2 - 1 = m - y.2 - 1 := by
    simp only [Prod.snd_sub]; ring
  have e2 : ((y - eC p g.right).1 - (m - (eC p g.right).2) + (y - eC p g.right).2 + 1,
      (y - eC p g.right).2 + 1) = (y.1 - m + y.2 + 1, y.2 + 1) - eC p g.right := by
    simp only [Prod.fst_sub, Prod.snd_sub]; congr 1 <;> ring
  rw [e1, e2, ← hc]
  ring

omit [Fact (p ≠ 2)] in
theorem xp_sub (y δ ab : ZMod p × ZMod p) : xp p (y - δ) ab = xp p y ab - δ := by
  simp only [xp, Prod.fst_sub, Prod.snd_sub]; congr 1 <;> ring

omit [Fact (p ≠ 2)] in
theorem xm_sub (y δ ab : ZMod p × ZMod p) : xm p (y - δ) ab = xm p y ab - δ := by
  simp only [xm, Prod.fst_sub, Prod.snd_sub]; congr 1 <;> ring

theorem ell_xp_add_xm (y ab : ZMod p × ZMod p) (a : ZMod p × ZMod p × ZMod p) :
    ell p (xp p y ab) a + ell p (xm p y ab) a = 2 * ell p y a := by
  have h2 := two_ne_zero_zmod p
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  simp only [ell_apply, xp, xm, Bf]
  field_simp
  ring

theorem sigmaMap_equivariant (hζ : ζ ^ p ^ gammaP p = 1) (Φ : ZMod p × ZMod p → K) (g : P p)
    (f f' : ZMod p × ZMod p → K) :
    sigmaMap p K Φ (monoRep (dV p 1 1) hζ g f) (monoRep (dV p 1 1) hζ g f') =
      monoRep (dV p 2 2) hζ g (sigmaMap p K Φ f f') := by
  ext y
  have hsV : ∀ c n, (dV p c n).shift (eC p g.right) = eC p g.right := fun _ _ => rfl
  rw [monoRep_apply, sigmaMap_apply, sigmaMap_apply, hsV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp only [monoRep_apply, hsV, xp_sub, xm_sub]
  have hc := monoCoef_mul_eq hζ (dV p 1 1) (dV p 1 1) (dV p 2 2) g (xp p y ab) (xm p y ab) y
    (by rfl) (fun a => by simp only [dV_wt, one_mul, ell_xp_add_xm])
  rw [← hc]
  ring

end OddIso

end
