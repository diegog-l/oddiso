module

public import OddIso.Adm.Gen

@[expose] public section

/-!
# M5: Lemma 5.3 (`lem:bound`), the shape of `ρ ∈ Γ₁`

Let `ρ ∈ Aut(PM)` with `ρ(ā) = ā`, and let `F : U → U` be an injective `K`-linear map with
`F(g·u) = ρ(g)·F(u)` (`U = U₁ ⊕ U₂`). Then (`shape_of_inter`):
* `ρ(v̄) = v̄` (`rho_vM`), and `F` preserves `U₁` and `U₂` (`inter_fst`, `inter_snd`);
* (inside the proof) `ρ(w̄₁) = (0, (0, 1, μ), 0)`;
* `X = ρ(w̄₀) = (n_X, (1, x₁, x₂), (x_s, 0))`, `S = ρ(s̄) = (n_S, (0, t₀, s₂), (1, 0))`,
  `T = ρ(t̄) = (n_T, (t₀, t₁, t₂), (t_s, 1))`, with `p n_X = p n_T = 0`,
  `ζ^{n_S} ω^{t₀} = 1`, and `t₀ = 0` if `p = 3`.

In Lean the group `P` is the opposite of the paper's group, so the conditions differ from the
paper's in form (not in content). They are derived from the commutator formula `commM`, the
centre of `PM`, and the eigenvalues of `v̄`, `w̄₁`, `s̄` on `U₁` and `U₂`.
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

/-! ### Facts about `PM` -/

theorem pow_n (x : PM p) (k : ℕ) : (x ^ k).n = k • x.n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_n, ih, succ_nsmul]

theorem commM_eq_zero {x y : PM p} (h : x * y = y * x) : dlt x.e y.a - dlt y.e x.a = 0 := by
  have h1 : x * y * x⁻¹ * y⁻¹ = 1 := by rw [h]; group
  rw [commM] at h1
  exact congrArg PM.a h1

theorem map_comm (ρ : PM p ≃* PM p) (x y : PM p) :
    ρ (x * y * x⁻¹ * y⁻¹) = inA (dlt (ρ x).e (ρ y).a - dlt (ρ y).e (ρ x).a) := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, commM]

theorem vM_central (x : PM p) : vM * x = x * vM := by
  refine PM.ext (by simp [vM, inA, add_comm]) ?_ (by simp [vM, inA])
  simp only [mul_a, vM, inA, eAct]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [tri_zero]; ring

theorem map_central (ρ : PM p ≃* PM p) {g : PM p} (hg : ∀ x, g * x = x * g) (x : PM p) :
    ρ g * x = x * ρ g := by
  obtain ⟨y, rfl⟩ := ρ.surjective x
  rw [← map_mul, ← map_mul, hg]

theorem w0M_w1M : (w0M : PM p) * w1M = w1M * w0M := by
  rw [w0M, w1M, ← inA_add, ← inA_add, add_comm]

theorem sM_w1M : (sM : PM p) * w1M = w1M * sM := by
  refine PM.ext (by simp [sM, w1M, inA, inE]) ?_ (by simp [sM, w1M, inA, inE])
  simp only [mul_a, sM, w1M, inA, inE, eAct]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

theorem sM_tM : (sM : PM p) * tM = tM * sM := by
  rw [sM, tM, ← inE_add, ← inE_add, add_comm]

theorem tM_w1M : (tM : PM p) * w1M * tM⁻¹ * w1M⁻¹ = vM := by
  rw [commM]
  simp [vM, w1M, tM, inA, inE, dlt, tri]

omit [Fact (p ≠ 2)] in
theorem nsmul_char_eq_zero {V : Type} [AddCommGroup V] [Module (ZMod p) V] (v : V) : p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem w0M_pow : (w0M : PM p) ^ p = 1 := by
  rw [w0M, ← inA_nsmul, nsmul_char_eq_zero]; rfl

theorem tM_pow : (tM : PM p) ^ p = 1 := by
  rw [tM, ← inE_nsmul, nsmul_char_eq_zero]; rfl

theorem pow_three_a (n : ZMod (p ^ gammaP p)) (a0 a1 a2 s : ZMod p) :
    ((⟨n, (a0, a1, a2), (s, 1)⟩ : PM p) ^ 3).a.2.2 = 3 * a2 + 3 * a1 + a0 + 3 * s * a0 := by
  have h2 := two_ne_zero_zmod p
  simp only [pow_succ, pow_zero, one_mul, mul_a, mul_e, eAct, Prod.mk_add_mk, tri]
  field_simp
  ring

/-! ### The action on `U` -/

section Rep

variable {K : Type} [Field K] (ζ : K)

/-- The action of `PM` on `U = U₁ ⊕ U₂`. -/
def actU (g : PM p) (u : UQ p K) : UQ p K := (repM (dU p) ζ g u.1, repM (dV p 1 1) ζ g u.2)

omit [Fact (p ≠ 2)] in
theorem dU_shift (e : ZMod p × ZMod p) : (dU p).shift e = e.2 := rfl

theorem dV_shift (c : ZMod p) (n : ℕ) (e : ZMod p × ZMod p) : (dV p c n).shift e = e := rfl

omit [Fact (p ≠ 2)] in
theorem repM_zero {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι) (g : PM p) :
    repM Dm ζ g 0 = 0 := by
  funext y; simp [repM_apply]

omit [Fact (p ≠ 2)] in
theorem repM_smul {ι : Type} [AddCommGroup ι] (Dm : MonoData p ι) (g : PM p) (l : K)
    (f : ι → K) : repM Dm ζ g (l • f) = l • repM Dm ζ g f := by
  funext y; simp [repM_apply]; ring

theorem actU_smul (g : PM p) (l : K) (u : UQ p K) : actU ζ g (l • u) = l • actU ζ g u := by
  simp [actU, repM_smul]

omit [Fact (p ≠ 2)] in
/-- An element with `t = 0`, `a₀ = 0` acts on `U₁` as the scalar `ζ^n ω^{a₁}`. -/
theorem repM_dU_scalar (g : PM p) (ht : g.e.2 = 0) (h0 : g.a.1 = 0) (f : ZMod p → K) :
    repM (dU p) ζ g f = (ζ ^ g.n.val * omg p ζ ^ g.a.2.1.val) • f := by
  funext m
  simp [repM_apply, coefM, dU_wt, dU_shift, ht, h0, show (dU p).n = 1 from rfl]

theorem actU_inA00 (c : ZMod p) (u : UQ p K) :
    actU ζ (inA (0, 0, c)) u = (u.1, omg p ζ ^ c.val • u.2) := by
  simp only [actU]
  rw [repM_dU_central ζ _ rfl rfl rfl, repM_dV_central ζ _ _ _ rfl rfl rfl]
  simp [inA]

end Rep

/-! ### The shape lemma -/

section Shape

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))
  (ρ : PM p ≃* PM p) (F : UQ p K →ₗ[K] UQ p K)

/-- `F` is an injective intertwiner `U → U^ρ`. -/
def IsInter : Prop := Function.Injective F ∧ ∀ g u, F (actU ζ g u) = actU ζ (ρ g) (F u)

omit [Fact (p ≠ 2)] in
theorem omg_ne_one (hζ : IsPrimitiveRoot ζ (p ^ gammaP p)) : omg p ζ ≠ 1 :=
  (omg_isPrimitiveRoot hζ).ne_one hp.out.one_lt

theorem eq_zero_of_smul_eq_self {V : Type} [AddCommGroup V] [Module K V] {l : K} (hl : l ≠ 1)
    {v : V} (h : l • v = v) : v = 0 := by
  have : (l - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl)

omit [Fact (p ≠ 2)] in
theorem omg_pow_one : omg p ζ ^ (1 : ZMod p).val = omg p ζ := by
  rw [ZMod.val_one, pow_one]

variable {ρ F}

/-- The image of `v̄` under `ρ` is central and a commutator. -/
theorem rho_vM_eq : ρ vM = inA (0, 0, (ρ vM).a.2.2) := by
  obtain ⟨he, h0, h1⟩ := central_PM (map_central ρ vM_central)
  have hn : (ρ vM).n = 0 := by
    rw [vM_eq, map_comm]; rfl
  exact PM.ext hn (Prod.ext h0 (Prod.ext h1 rfl)) he

include hζ

theorem rho_vM (hF : IsInter (ζ := ζ) ρ F) : ρ vM = vM := by
  set c := (ρ vM).a.2.2
  have hv : ρ vM = inA (0, 0, c) := rho_vM_eq
  have hω := omg_ne_one hζ
  set f : ZMod p × ZMod p → K := Pi.single 0 1
  have hf : f ≠ 0 := fun h => by simpa [f] using congrFun h 0
  set w := F (0, f)
  have hw : w ≠ 0 := fun h => by
    have := hF.1 (h.trans (map_zero F).symm)
    exact hf (congrArg Prod.snd this)
  have key := hF.2 vM (0, f)
  rw [hv, show (vM : PM p) = inA (0, 0, 1) from rfl, actU_inA00, actU_inA00, omg_pow_one] at key
  have e : ((0 : ZMod p → K), omg p ζ • f) = omg p ζ • ((0 : ZMod p → K), f) := by simp
  rw [e, map_smul] at key
  have h1 : w.1 = 0 := eq_zero_of_smul_eq_self hω (congrArg Prod.fst key)
  have h2 : omg p ζ • w.2 = omg p ζ ^ c.val • w.2 := congrArg Prod.snd key
  have hw2 : w.2 ≠ 0 := fun h => hw (Prod.ext h1 h)
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw2
  have h3 := congrFun h2 x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3 hx
  have h4 : omg p ζ ^ (1 : ZMod p).val = omg p ζ ^ c.val := by
    rw [omg_pow_one]; exact mul_right_cancel₀ hx h3
  have hc : (1 : ZMod p) = c := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    exact pow_val_inj (omg_isPrimitiveRoot hζ) h4
  rw [hv, ← hc]; rfl

/-- `F` maps `U₁` into `U₁`. -/
theorem inter_fst (hF : IsInter (ζ := ζ) ρ F) (f : ZMod p → K) : (F (f, 0)).2 = 0 := by
  have key := hF.2 vM (f, 0)
  rw [rho_vM hζ hF, show (vM : PM p) = inA (0, 0, 1) from rfl, actU_inA00, actU_inA00,
    omg_pow_one, smul_zero] at key
  exact eq_zero_of_smul_eq_self (omg_ne_one hζ) (congrArg Prod.snd key).symm

/-- `F` maps `U₂` into `U₂`. -/
theorem inter_snd (hF : IsInter (ζ := ζ) ρ F) (f : ZMod p × ZMod p → K) : (F (0, f)).1 = 0 := by
  have key := hF.2 vM (0, f)
  rw [rho_vM hζ hF, show (vM : PM p) = inA (0, 0, 1) from rfl, actU_inA00, actU_inA00,
    omg_pow_one] at key
  have e : ((0 : ZMod p → K), omg p ζ • f) = omg p ζ • ((0 : ZMod p → K), f) := by simp
  rw [e, map_smul] at key
  exact eq_zero_of_smul_eq_self (omg_ne_one hζ) (congrArg Prod.fst key)

/-- Scalars on `U₁` are preserved. -/
theorem scalar_eq (hF : IsInter (ζ := ζ) ρ F) {g : PM p} {l l' : K}
    (h1 : ∀ f, repM (dU p) ζ g f = l • f) (h2 : ∀ f, repM (dU p) ζ (ρ g) f = l' • f) :
    l = l' := by
  set f : ZMod p → K := Pi.single 0 1
  have hf : f ≠ 0 := fun h => by simpa [f] using congrFun h 0
  set w := F (f, 0)
  have hw : w ≠ 0 := fun h => by
    have := hF.1 (h.trans (map_zero F).symm)
    exact hf (congrArg Prod.fst this)
  have hw1 : w.1 ≠ 0 := fun h => hw (Prod.ext h (inter_fst hζ hF f))
  have key := hF.2 g (f, 0)
  have e : actU ζ g (f, 0) = l • (f, (0 : ZMod p × ZMod p → K)) := by
    simp [actU, h1, repM_zero]
  rw [e, map_smul] at key
  have k1 := congrArg Prod.fst key
  simp only [actU, Prod.smul_fst, h2] at k1
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw1
  have k2 := congrFun k1 x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at k2 hx
  exact mul_right_cancel₀ hx k2

/-- The shape of `ρ` (Lemma 5.3), in the coordinates of `PM`. -/
structure Shape (ζ : K) (ρ : PM p ≃* PM p) : Prop where
  a : ρ aM = aM
  v : ρ vM = vM
  Xe : (ρ w0M).e.2 = 0
  Xa : (ρ w0M).a.1 = 1
  Se : (ρ sM).e = (1, 0)
  Sa : (ρ sM).a.1 = 0
  Sa1 : (ρ sM).a.2.1 = (ρ tM).a.1
  Sn : ζ ^ (ρ sM).n.val * omg p ζ ^ (ρ sM).a.2.1.val = 1
  Te : (ρ tM).e.2 = 1
  Xn : p • (ρ w0M).n = 0
  Tn : p • (ρ tM).n = 0
  T3 : p = 3 → (ρ tM).a.1 = 0

theorem shape_of_inter (ha : ρ aM = aM) (hF : IsInter (ζ := ζ) ρ F) : Shape ζ ρ := by
  have hv := rho_vM hζ hF
  have hω := omg_isPrimitiveRoot hζ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨X, hX⟩ : ∃ X, ρ w0M = X := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, ρ sM = S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, ρ tM = T := ⟨_, rfl⟩
  obtain ⟨W, hW'⟩ : ∃ W, ρ w1M = W := ⟨_, rfl⟩
  -- `ρ(w̄₁) = (0, (0, λ, μ), 0)` with `λ = 1`
  have hW : W = inA (dlt T.e X.a - dlt X.e T.a) := by
    rw [← hW', ← hT, ← hX, w1M_eq, map_comm]
  have hWn : W.n = 0 := by rw [hW]; rfl
  have hWe : W.e = 0 := by rw [hW]; rfl
  have hW0 : W.a.1 = 0 := by rw [hW]; simp [inA, dlt]
  have hW1 : W.a.2.1 = 1 := by
    have h1 : ∀ f, repM (dU p) ζ w1M f = (ζ ^ (0 : ZMod (p ^ gammaP p)).val *
        omg p ζ ^ (1 : ZMod p).val) • f :=
      repM_dU_scalar ζ w1M rfl rfl
    have h2 := repM_dU_scalar ζ (ρ w1M) (by rw [hW', hWe]; rfl) (by rw [hW']; exact hW0)
    have := scalar_eq hζ hF h1 h2
    rw [hW', hWn] at this
    have h3 : omg p ζ ^ (1 : ZMod p).val = omg p ζ ^ W.a.2.1.val := by simpa using this
    exact (pow_val_inj hω h3).symm
  have hWa : W.a = (0, 1, W.a.2.2) := Prod.ext hW0 (Prod.ext hW1 rfl)
  -- `X.t = 0`, `S.t = 0`
  have hXt : X.e.2 = 0 := by
    have h := commM_eq_zero (x := X) (y := W) (by rw [← hX, ← hW', ← map_mul, ← map_mul, w0M_w1M])
    have := congrArg (fun a => a.2.2) h
    rw [hWa, hWe] at this
    simpa [dlt, tri_zero] using this
  have hSt : S.e.2 = 0 := by
    have h := commM_eq_zero (x := S) (y := W) (by rw [← hS, ← hW', ← map_mul, ← map_mul, sM_w1M])
    have := congrArg (fun a => a.2.2) h
    rw [hWa, hWe] at this
    simpa [dlt, tri_zero] using this
  -- `T.t = 1`
  have hTt : T.e.2 = 1 := by
    have h := map_comm ρ tM w1M
    rw [tM_w1M, hv, hT, hW', hWa, hWe] at h
    have := congrArg (fun x : PM p => x.a.2.2) h
    simpa [vM, inA, dlt, tri_zero] using this.symm
  -- `X.a₀ = 1`
  have hXa : X.a.1 = 1 := by
    have h := map_comm ρ tM w0M
    rw [← w1M_eq, hT, hX, hW', hW] at h
    have h' : (dlt T.e X.a - dlt X.e T.a) = (0, 1, W.a.2.2) := by
      rw [← hWa, hW]; rfl
    have := congrArg (fun a => a.2.1) h'
    simp only [dlt, Prod.snd_sub, Prod.fst_sub, hTt, hXt] at this
    simpa using this
  -- `S.a₀ = 0` and `S.a₁ = S.s T.a₀`
  have hST := commM_eq_zero (x := S) (y := T) (by rw [← hS, ← hT, ← map_mul, ← map_mul, sM_tM])
  have hSa : S.a.1 = 0 := by
    have := congrArg (fun a => a.2.1) hST
    simp only [dlt, Prod.snd_sub, Prod.fst_sub, Prod.snd_zero, Prod.fst_zero, hSt, hTt] at this
    linear_combination -this
  -- `S.s = 1`
  have hSs : S.e.1 = 1 := by
    have h := map_comm ρ sM w0M
    rw [← vM_eq, hv, hS, hX] at h
    have := congrArg (fun x : PM p => x.a.2.2) h
    simp only [vM, inA, dlt, Prod.snd_sub, hSt, hXt, hXa, hSa, tri_zero] at this
    linear_combination -this
  have hSa1 : S.a.2.1 = T.a.1 := by
    have := congrArg (fun a => a.2.2) hST
    simp only [dlt, Prod.snd_sub, Prod.snd_zero, hSt, hTt, hSa, hSs, tri_zero]
      at this
    linear_combination -this
  -- the scalar of `S` on `U₁`
  have hSn : ζ ^ S.n.val * omg p ζ ^ S.a.2.1.val = 1 := by
    have h1 : ∀ f, repM (dU p) ζ sM f = (ζ ^ (0 : ZMod (p ^ gammaP p)).val *
        omg p ζ ^ (0 : ZMod p).val) • f :=
      repM_dU_scalar ζ sM rfl rfl
    have h2 := repM_dU_scalar ζ (ρ sM) (by rw [hS]; exact hSt) (by rw [hS]; exact hSa)
    have := scalar_eq hζ hF h1 h2
    rw [hS] at this
    simpa using this.symm
  -- orders
  have hXn : p • X.n = 0 := by
    have := congrArg PM.n (show X ^ p = 1 by rw [← hX, ← map_pow, w0M_pow, map_one])
    rwa [pow_n] at this
  have hTn : p • T.n = 0 := by
    have := congrArg PM.n (show T ^ p = 1 by rw [← hT, ← map_pow, tM_pow, map_one])
    rwa [pow_n] at this
  have hT3 : p = 3 → T.a.1 = 0 := by
    intro h3
    have hTe : T = ⟨T.n, (T.a.1, T.a.2.1, T.a.2.2), (T.e.1, 1)⟩ :=
      PM.ext rfl rfl (Prod.ext rfl hTt)
    have hpow : T ^ 3 = 1 := by
      have : T ^ p = 1 := by rw [← hT, ← map_pow, tM_pow, map_one]
      exact (congrArg (fun k : ℕ => T ^ k) h3.symm).trans this
    have := congrArg (fun x : PM p => x.a.2.2) hpow
    rw [hTe] at this
    simp only [pow_three_a] at this
    have h30 : (3 : ZMod p) = 0 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_cast, ← h3, ZMod.natCast_self]
    rw [h30] at this
    simpa using this
  subst hX hS hT
  exact ⟨ha, hv, hXt, hXa, Prod.ext hSs hSt, hSa, hSa1, hSn, hTt, hXn, hTn, hT3⟩

end Shape

end Adm

end OddIso

end
