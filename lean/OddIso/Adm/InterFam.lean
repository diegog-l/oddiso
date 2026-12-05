module

public import OddIso.Adm.InterMono

@[expose] public section

/-!
# M5: intertwining data for `ρ₁^k, ρ₂^k, ρ₃^k, ρ₄^k, ρ₆^k`

See the table in `InterMono`. `interMono` assembles the data from the criteria; the families
are `interTw1`, `interTw2`, `interTw3`, `interF4`, `interF6`.
-/

noncomputable section

namespace OddIso

namespace Adm

variable {p : ℕ} [hp : Fact p.Prime] [GammaP p] [Fact (p ≠ 2)]

section Fam

variable {K : Type} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ gammaP p))

local notation "ω" => omg p ζ

/-- Intertwining data from monomial maps (see `monoB_inter_dU`, `monoB_inter_dV`,
`piMap_monoB`, `sigmaMap_monoB`). -/
def interMono (ρ : PM p ≃* PM p) (N : PM p → ZMod p) (hEn : ∀ g, (ρ g).n = g.n + zEmb (N g))
    (W1 : ZMod p → ZMod p) (π1 : ZMod p ≃ ZMod p)
    (W2 WG1 WG2 : ZMod p × ZMod p → ZMod p) (π2 πG1 πG2 : ZMod p × ZMod p ≃ ZMod p × ZMod p)
    (h1π : ∀ g x, π1 (x - g.e.2) = π1 x - (ρ g).e.2)
    (h1W : ∀ g x, W1 x + (g.a.2.1 - x * g.a.1) =
      N g + ((ρ g).a.2.1 - π1 x * (ρ g).a.1) + W1 (x - g.e.2))
    (h2π : ∀ g x, π2 (x - g.e) = π2 x - (ρ g).e)
    (h2W : ∀ g x, W2 x + 1 * ell p x g.a =
      ((1 : ℕ) : ZMod p) * N g + 1 * ell p (π2 x) (ρ g).a + W2 (x - g.e))
    (k1π : ∀ g x, πG1 (x - g.e) = πG1 x - (ρ g).e)
    (k1W : ∀ g x, WG1 x + 1 * ell p x g.a =
      ((2 : ℕ) : ZMod p) * N g + 1 * ell p (πG1 x) (ρ g).a + WG1 (x - g.e))
    (k2π : ∀ g x, πG2 (x - g.e) = πG2 x - (ρ g).e)
    (k2W : ∀ g x, WG2 x + 2 * ell p x g.a =
      ((2 : ℕ) : ZMod p) * N g + 2 * ell p (πG2 x) (ρ g).a + WG2 (x - g.e))
    (φ : ZMod p → K) (P τ : ZMod p → ZMod p)
    (pidx : ∀ m x, πG1 (x.1 + m - x.2, x.2 - 1) =
      ((π2 x).1 + π1 m - (π2 x).2, (π2 x).2 - 1))
    (pτ : ∀ m x, τ (π1 m - (π2 x).2) = m - x.2)
    (pW : ∀ m x, WG1 (x.1 + m - x.2, x.2 - 1) = W1 m + W2 x + P (π1 m - (π2 x).2))
    (Φ : ZMod p × ZMod p → K) (Q : ZMod p × ZMod p → ZMod p)
    (σ : ZMod p × ZMod p → ZMod p × ZMod p)
    (sidx : ∀ u v, πG2 ((u.1 + v.1) / 2 - (u.2 - v.2) ^ 2 / 8, (u.2 + v.2) / 2) =
      (((π2 u).1 + (π2 v).1) / 2 - ((π2 u).2 - (π2 v).2) ^ 2 / 8, ((π2 u).2 + (π2 v).2) / 2))
    (sτ : ∀ u v, σ (π2 u - π2 v) = u - v)
    (sW : ∀ u v, WG2 ((u.1 + v.1) / 2 - (u.2 - v.2) ^ 2 / 8, (u.2 + v.2) / 2) =
      W2 u + W2 v + Q (π2 u - π2 v)) :
    Inter ζ ρ φ (fun x => ω ^ (P x).val * φ (τ x)) Φ (fun ab => ω ^ (Q ab).val * Φ (σ ab)) where
  F1 := monoB (fun x => ω ^ (W1 x).val) π1
  F2 := monoB (fun x => ω ^ (W2 x).val) π2
  G1 := monoB (fun x => ω ^ (WG1 x).val) πG1
  G2 := monoB (fun x => ω ^ (WG2 x).val) πG2
  i1 := monoB_injective (fun _ => ew_ne_zero hζ _) _
  i2 := monoB_injective (fun _ => ew_ne_zero hζ _) _
  j1 := monoB_injective (fun _ => ew_ne_zero hζ _) _
  j2 := monoB_injective (fun _ => ew_ne_zero hζ _) _
  h1 := monoB_inter_dU hζ ρ N hEn W1 π1 h1π h1W
  h2 := monoB_inter_dV hζ 1 1 ρ N hEn W2 π2 h2π h2W
  k1 := monoB_inter_dV hζ 1 2 ρ N hEn WG1 πG1 k1π k1W
  k2 := monoB_inter_dV hζ 2 2 ρ N hEn WG2 πG2 k2π k2W
  hπ := piMap_monoB hζ φ P τ W1 π1 W2 WG1 π2 πG1 pidx pτ pW
  hσ := sigmaMap_monoB hζ Φ Q σ W2 WG2 π2 πG2 sidx sτ sW

theorem two_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p

theorem eight_ne : (8 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod p
  rw [show (8 : ZMod p) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2

omit [Fact (p ≠ 2)] in
theorem ew_zero' : ω ^ (0 : ZMod p).val = 1 := by simp

/-- `ρ₁^k`: `φ' = φ(x - k)`, `Φ' = Φ`. -/
def interTw1 (k : ZMod p) (φ : ZMod p → K) (Φ : ZMod p × ZMod p → K) :
    Inter ζ (tw1 k) φ (fun x => φ (x - k)) Φ Φ :=
  Inter.castT (by funext x; simp) (by funext ab; simp)
    (interMono hζ (tw1 k) (fun g => k * g.a.1) (fun _ => rfl) (fun _ => 0) (Equiv.addRight k)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (Equiv.addRight (k, 0))
      (Equiv.addRight (2 * k, 0)) (Equiv.addRight (k, 0))
      (fun g x => by simp [tw1_apply]; ring)
      (fun g x => by simp [tw1_apply]; ring)
      (fun g x => by simp [tw1_apply]; abel)
      (fun g x => by simp [tw1_apply, ell_apply]; ring)
      (fun g x => by simp [tw1_apply]; abel)
      (fun g x => by simp [tw1_apply, ell_apply]; ring)
      (fun g x => by simp [tw1_apply]; abel)
      (fun g x => by simp [tw1_apply, ell_apply]; ring)
      φ (fun _ => 0) (fun x => x - k)
      (fun m x => by refine Prod.ext ?_ ?_ <;> simp <;> ring)
      (fun m x => by simp; ring)
      (fun m x => by simp)
      Φ (fun _ => 0) id
      (fun u v => by
        have := two_ne (p := p); have := eight_ne (p := p)
        refine Prod.ext ?_ ?_ <;> simp <;> (try field_simp) <;> ring)
      (fun u v => by simp)
      (fun u v => by simp))

theorem four_ne : (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod p
  rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

/-- `ρ₂^k`: `φ' = ω^{-kx-2k} φ`, `Φ' = Φ`. -/
def interTw2 (k : ZMod p) (φ : ZMod p → K) (Φ : ZMod p × ZMod p → K) :
    Inter ζ (tw2 k) φ (fun x => ω ^ (-k * x - 2 * k).val * φ x) Φ Φ :=
  Inter.castT (by funext x; simp) (by funext ab; simp)
    (interMono hζ (tw2 k) (fun g => k * g.e.2) (fun _ => rfl) (fun m => k * m) (Equiv.refl _)
      (fun x => k * x.2) (fun x => 2 * k * x.2) (fun x => 2 * k * x.2) (Equiv.refl _)
      (Equiv.refl _) (Equiv.refl _)
      (fun g x => by simp [tw2_apply])
      (fun g x => by simp [tw2_apply]; ring)
      (fun g x => by simp [tw2_apply])
      (fun g x => by simp [tw2_apply]; ring)
      (fun g x => by simp [tw2_apply])
      (fun g x => by simp [tw2_apply]; ring)
      (fun g x => by simp [tw2_apply])
      (fun g x => by simp [tw2_apply]; ring)
      φ (fun x => -k * x - 2 * k) id
      (fun m x => by simp)
      (fun m x => by simp)
      (fun m x => by simp <;> ring)
      Φ (fun _ => 0) id
      (fun u v => by simp)
      (fun u v => by simp)
      (fun u v => by
        have := two_ne (p := p)
        simp <;> field_simp <;> ring))

/-- `ρ₃^k`: `φ' = ω^{kx} φ`, `Φ'(a, b) = ω^{-kb²/4} Φ(a, b)`. -/
def interTw3 (k : ZMod p) (φ : ZMod p → K) (Φ : ZMod p × ZMod p → K) :
    Inter ζ (tw3 k) φ (fun x => ω ^ (k * x).val * φ x) Φ
      (fun ab => ω ^ (-k * ab.2 ^ 2 / 4).val * Φ ab) :=
  Inter.castT (by funext x; simp) (by funext ab; simp)
    (interMono hζ (tw3 k) (fun _ => 0) (fun g => by simp [tw3_apply]) (fun _ => 0)
      (Equiv.refl _)
      (fun x => k * x.1) (fun x => k * x.1) (fun x => 2 * k * x.1) (Equiv.refl _)
      (Equiv.refl _) (Equiv.refl _)
      (fun g x => by simp [tw3_apply])
      (fun g x => by simp [tw3_apply])
      (fun g x => by simp [tw3_apply])
      (fun g x => by simp [tw3_apply, ell_apply]; ring)
      (fun g x => by simp [tw3_apply])
      (fun g x => by simp [tw3_apply, ell_apply]; ring)
      (fun g x => by simp [tw3_apply])
      (fun g x => by simp [tw3_apply, ell_apply]; ring)
      φ (fun x => k * x) id
      (fun m x => by simp)
      (fun m x => by simp)
      (fun m x => by simp; ring)
      Φ (fun ab => -k * ab.2 ^ 2 / 4) id
      (fun u v => by simp)
      (fun u v => by simp)
      (fun u v => by
        have := two_ne (p := p); have := eight_ne (p := p); have := four_ne (p := p)
        simp; field_simp; ring))

variable (p) in
/-- `(i, j) ↦ (i + kj + B(k), j + k)`. -/
def pi4 (k : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 + k * x.2 + Bf p k, x.2 + k)
  invFun x := (x.1 - k * (x.2 - k) - Bf p k, x.2 - k)
  left_inv x := by ext <;> simp <;> ring
  right_inv x := by ext <;> simp <;> ring

omit [Fact (p ≠ 2)] in
theorem pi4_apply (k : ZMod p) (x : ZMod p × ZMod p) :
    pi4 p k x = (x.1 + k * x.2 + Bf p k, x.2 + k) := rfl

/-- `ρ₄^k`: `φ' = φ(x + k)`, `Φ'(a, b) = Φ(a - kb, b)`. -/
def interF4 (k : ZMod p) (φ : ZMod p → K) (Φ : ZMod p × ZMod p → K) :
    Inter ζ (f4 k) φ (fun x => φ (x + k)) Φ (fun ab => Φ (ab.1 - k * ab.2, ab.2)) :=
  Inter.castT (by funext x; simp) (by funext ab; simp)
    (interMono hζ (f4 k) (fun _ => 0) (fun g => by simp [f4_apply]) (fun _ => 0)
      (Equiv.refl _)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (pi4 p k) (pi4 p k) (pi4 p k)
      (fun g x => by simp [f4_apply])
      (fun g x => by simp [f4_apply] <;> simp)
      (fun g x => by simp only [pi4_apply, f4_apply]; ext <;> simp <;> ring)
      (fun g x => by
        have := two_ne (p := p)
        simp only [f4_apply, pi4_apply, ell_apply, Bf, Nat.cast_one,
          mul_zero, add_zero, zero_add]; field_simp; ring)
      (fun g x => by simp only [pi4_apply, f4_apply]; ext <;> simp <;> ring)
      (fun g x => by
        have := two_ne (p := p)
        simp only [f4_apply, pi4_apply, ell_apply, Bf,
          Nat.cast_ofNat, mul_zero, add_zero, zero_add]; field_simp; ring)
      (fun g x => by simp only [pi4_apply, f4_apply]; ext <;> simp <;> ring)
      (fun g x => by
        have := two_ne (p := p)
        simp only [f4_apply, pi4_apply, ell_apply, Bf,
          Nat.cast_ofNat, mul_zero, add_zero, zero_add]; field_simp; ring)
      φ (fun _ => 0) (fun x => x + k)
      (fun m x => by simp only [pi4_apply, Equiv.refl_apply]; ext <;> simp <;> ring)
      (fun m x => by simp [pi4_apply] <;> ring)
      (fun m x => by simp)
      Φ (fun _ => 0) (fun ab => (ab.1 - k * ab.2, ab.2))
      (fun u v => by
        have := two_ne (p := p); have := eight_ne (p := p)
        simp only [pi4_apply]
        refine Prod.ext ?_ ?_ <;> simp [Bf] <;> field_simp <;> ring)
      (fun u v => by simp only [pi4_apply]; ext <;> simp <;> ring)
      (fun u v => by simp))

/-- The exponent of `ρ₆^k` on `V_c[n]`: `k(-i(cj + n) + c C(j))`, `C(j) = binom(j+2, 3)`. -/
def W6 (k c n : ZMod p) (x : ZMod p × ZMod p) : ZMod p :=
  k * (-x.1 * (c * x.2 + n) + c * C3 p (x.2 + 2))

theorem W6_eq (k : ZMod p) (hk : p = 3 → k = 0) (c n : ZMod p) (g : PM p) (x : ZMod p × ZMod p) :
    W6 k c n x + c * ell p x g.a =
      n * (-(k * g.e.1)) + c * ell p x (f6 k hk g).a + W6 k c n (x - g.e) := by
  by_cases h3 : p = 3
  · have := hk h3; subst this; simp [W6, f6_apply]
  have h2 := two_ne_zero_zmod p
  have h6 := six_ne_zero h3
  simp only [W6, f6_apply, ell_apply, C3, tri, Bf, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

/-- `ρ₆^k` (`p ≥ 5`, or `k = 0`): `φ' = ω^{k tri(x)} φ`, `Φ'(a, b) = ω^{kab/2} Φ(a, b)`. -/
def interF6 (k : ZMod p) (hk : p = 3 → k = 0) (φ : ZMod p → K) (Φ : ZMod p × ZMod p → K) :
    Inter ζ (f6 k hk) φ (fun x => ω ^ (k * tri p x).val * φ x) Φ
      (fun ab => ω ^ (k * ab.1 * ab.2 / 2).val * Φ ab) :=
  Inter.castT (by funext x; simp) (by funext ab; simp)
    (interMono hζ (f6 k hk) (fun g => -(k * g.e.1))
      (fun g => by simp [f6_apply, sub_eq_add_neg, zEmb_neg])
      (fun m => -k * Bf p m) (Equiv.refl _)
      (W6 k 1 1) (W6 k 1 2) (W6 k 2 2) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (fun g x => by simp [f6_apply])
      (fun g x => by
        have := two_ne (p := p)
        simp only [f6_apply, Bf, tri, Equiv.refl_apply]; field_simp; ring)
      (fun g x => by simp [f6_apply])
      (fun g x => by simpa using W6_eq k hk 1 1 g x)
      (fun g x => by simp [f6_apply])
      (fun g x => by simpa using W6_eq k hk 1 2 g x)
      (fun g x => by simp [f6_apply])
      (fun g x => by simpa using W6_eq k hk 2 2 g x)
      φ (fun x => k * tri p x) id
      (fun m x => by simp)
      (fun m x => by simp)
      (fun m x => by
        by_cases h3 : p = 3
        · have := hk h3; subst this; simp [W6]
        have h2 := two_ne_zero_zmod p
        have h6 := six_ne_zero h3
        simp only [W6, C3, tri, Bf, Equiv.refl_apply]; field_simp; ring)
      Φ (fun ab => k * ab.1 * ab.2 / 2) id
      (fun u v => by simp)
      (fun u v => by simp)
      (fun u v => by
        by_cases h3 : p = 3
        · have := hk h3; subst this; simp [W6]
        have h2 := two_ne_zero_zmod p
        have h6 := six_ne_zero h3
        have h8 := eight_ne (p := p)
        simp only [W6, C3, Equiv.refl_apply, Prod.fst_sub, Prod.snd_sub]; field_simp; ring))

end Fam

end Adm

end OddIso

end
