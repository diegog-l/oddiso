# Formalization plan

Target: the statements of `lean/Challenge.lean` (draft of 2026-12-05, **to be confirmed by D**):

* `OddIso.theorem_A` — Theorem A of `odd_iso_family.tex`: for distinct odd primes `p`, `q`,
  with `e`, `γ = e + 1 + val_p(q-1)` and `f = ord_{p^γ}(q)`, there are `p` pairwise
  non-isomorphic, directly indecomposable groups of order `p^(11+e+γ) q^(f(p+3p²))` with
  isomorphic integral group rings;
* `OddIso.odd_order_counterexample` — the two-group corollary;
* `OddIso.example_3_53` — the instance `(p, q) = (3, 53)`, order `3^16 · 53^60`.

The Lean project is `lean/` (Palomar project path `lean`). It starts from the complete
formalization `diegog-l/odd-iso-family-lean` (the special case `q ≡ -1 mod p^(e+1)`, proved by
a different route for the ring isomorphism) and reuses its group-theoretic parts; this is
called "old" below.

## Rules

* Palomar: every `.lean` file uses the module system (`module`, `public import`,
  `@[expose] public section`); at most 10 000 lines per file; `Challenge.lean` imports only
  Mathlib; proofs use only `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, no
  `axiom`, no `native_decide`); licence at the repository root.
* Statements in `Challenge.lean` change only with D's typed OK.
* Follow the paper's proof. Where the formalization deviates (e.g. a character-free argument),
  say so in the module docstring and below.
* Push regularly to `origin` (`diegog-l/oddiso`); `docs/DEVELOPMENT_LOG.md` records what was
  done and what is open, so that other agents can join.
* One heavy Lean process per agent; at most three at a time on the 16 GB machine.

## Conventions

* `p` odd prime: `(p : ℕ) [Fact p.Prime] [Fact (p ≠ 2)]`; `γ` is the class `GammaP p`
  (`gammaP p`, with `e < γ`, `e = tauP p`), installed locally in the final assembly.
* Groups: Mathlib `SemidirectProduct` with a left action; Lean's `P` is the opposite of the
  paper's group (see the header of `OddIso/GroupP.lean`).
* `k = GaloisField q f`, `ζ` a primitive `p^γ`-th root of unity in `k`.

## Map: paper → modules

| Paper | Content | Module(s) | Status |
|---|---|---|---|
| Conventions | `ε_L` | `Eps` | reused (old `Tools`/`Kappa`) |
| §2 Lemma 2.3 (approx) | elementary approximation at `p` | `Twist/Approx` | **new** (subagent A) |
| §2 Lemma 2.4 (W) | Whitehead: `D' + Σ θ^{-i} D_i` is a product of elementary units | `Twist/Whitehead` | **new** (subagent A) |
| §2 Lemma 2.5 (atp), Thm 2.1 (twist) | `Y_j` group basis of `ℤ[1/p]X`; `ℤX ≅ ℤY_j` | `Twist/Twist` | **new** (subagent A) |
| §3 Constr. 3.1, Prop. 3.2(a)–(e) | `P`, `N`, `σ`, … with `|a| = p^γ` | `GroupP`, `GroupP2`, `GroupP3`, `GroupZ` | adapt old (γ general) |
| §3 Prop. 3.2(d) | `z₀ ∈ [x, R₅u]`, `v ∈ [x, R₃w ⊕ R₅u]` for `x ∉ S` | `GroupP*` | adapt old (conjugacy lemmas) |
| §3 Prop. 3.2(f) | `Z(P) ∩ N = Z ≤ [P,P]` | new | **new** |
| §4 Lemma 4.2 (grading) | (a) orbit grading; (b) hyperplane idempotents; (c) | `Grading`, `Hyper` | **new** (subagent B) |
| §4.1 `κ`, Lemma 4.3, Lemma 4.4 (`Y_j ≅ Q ⋊_{σ^j} P`) | | `Kappa` | adapt old |
| §4.2 `θ`, Lemma 4.5 | central unit | `Theta` | **new** |
| §4.3 `D_i`, Lemma 4.6 | idempotents | `Dmat` | **new** |
| §4 Thm 4.1 (B) | `ℤ[Q ⋊_σ P] ≅ ℤ[Q ⋊ P]` | `ThmB` | **new** |
| §5 Prop. 5.1, Cor. 5.3, Lemma 5.5 | non-isomorphism criterion | `XY` | reuse old |
| §6 Lemmas 6.2, 6.3 (models, H), Constr. 6.4, Lemma 6.5 (Q) (a)(b) | | `Models`, `HomH`, `GroupQ`, `Field` | adapt old (`k = 𝔽_{q^f}`) |
| §6 Lemma 6.5(c) | (Q2) | `QTwo` | **new**, character-free: hyperplanes of `M` and `U` |
| §6 Lemma 6.7 (Abar) | semilinear criterion | `Adm/Steps` | adapt old (general Frobenius power) |
| §7 Prop. 7.1, Lemma 7.2, Prop. 7.3, Lemma 7.4, Thm 7.5 | `Γ₁` | `Adm/*` | reuse old |
| §7 Lemma 7.6 (`ρ_ε`), Thm 7.7 (explicit, with `η`) | other cosets | `Adm/Final` | **new** |
| §8 Prop. 8.2 | direct indecomposability | `Indecomp` | **new** |
| §8 Thm 8.1, Theorem A | assembly | `Main` | **new** |

Deviation (planned): (Q2) is used only through the idempotents `E_k`. Instead of primitive
idempotents of `Z(ℚQ)` (character theory), the formalization takes the idempotents
`ε_H - ε_M` (`H` an `𝔽_q`-hyperplane of `M = Z(Q)`) and `ε_{H'} - ε_Q` (`H' ⊇ M` of index
`q`), which are central, lie in `ℤ_(p)Q`, are orthogonal with sum `1 - ε_Q`, and are permuted
by `P` with stabilizers in `P₁` by the argument of Lemma 6.5(c).
