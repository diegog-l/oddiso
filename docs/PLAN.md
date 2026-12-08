# Formalization plan

Target: the statements of `lean/Challenge.lean` (the first three checked by Diego on 2026-12-06;
the fourth added after Palomar's review and approved by Diego on 2026-12-08):

* `OddIso.theorem_A` — Theorem A of `odd_iso_family.tex`: for distinct odd primes `p`, `q`,
  with `e`, `γ = e + 1 + val_p(q-1)` and `f = ord_{p^γ}(q)`, there are `p` pairwise
  non-isomorphic, directly indecomposable groups of order `p^(11+e+γ) q^(f(p+3p²))` with
  isomorphic integral group rings;
* `OddIso.odd_order_counterexample` — the two-group corollary;
* `OddIso.example_3_53` — the instance `(p, q) = (3, 53)`, order `3^16 · 53^60`;
* `OddIso.example_3_53_minimal` — Remark 8.4 (`rem:orders`): for distinct odd primes the order
  `p^(11+e+γ) q^(f(p+3p²))` is at least `3^16 · 53^60`, with equality exactly for `(3, 53)`.

The Lean project is `lean/` (Palomar project path `lean`).

## Rules

* Palomar: every `.lean` file uses the module system (`module`, `public import`,
  `@[expose] public section`); at most 10 000 lines per file; `Challenge.lean` imports only
  Mathlib; proofs use only `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, no
  `axiom`, no `native_decide`); licence at the repository root.
* Statements in `Challenge.lean` change only with Diego's typed OK.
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
| Conventions | `ε_L` | `Eps` | done |
| §2 Lemma 2.3 (approx) | elementary approximation at `p` | `Twist/Approx` | done |
| §2 Lemma 2.4 (W) | Whitehead: `D' + Σ θ^{-i} D_i` is a product of elementary units | `Twist/Whitehead` | done |
| §2 Lemma 2.5 (atp), Thm 2.1 (twist) | `Y_j` group basis of `ℤ[1/p]X`; `ℤX ≅ ℤY_j` (`j = 1`) | `Twist/Twist` | done |
| §3 Constr. 3.1, Prop. 3.2(a)–(e) | `P`, `N`, `σ`, … with `|a| = p^γ` | `GroupP`, `GroupP2`, `GroupP3`, `GroupZ` | done (γ general) |
| §3 Prop. 3.2(d) | `z₀ ∈ (1-c)(M₁)`, `v ∈ (1-c)(M₂)` for `φ(c) ≠ 0` | `GroupP2.zA_vA_mem_imC_sub` | done |
| §3 Prop. 3.2(f), §8 Prop. 8.2 Step 3 | no direct factor of `P` inside `N` | `GroupPF` (`noFactorInN`) | done |
| §4 Lemma 4.2 (grading) | (a) orbit grading; (b) hyperplane idempotents; (c) | `Grading`, `Hyper` | done |
| §4.1 `κ`, Lemma 4.3, Lemma 4.4 (`Y ≅ Q ⋊_σ P`) | | `Kappa` | done |
| §4 (Q2′) interface, `ψ`, `P₁` | `Q2Data act` | `Q2` | done |
| §4.3 `D_i`, Lemma 4.6 | interface `DData act`; construction | `DData`, `IdemD` (`XY.dData`) | done |
| §4.2 `θ`, Lemma 4.5, Thm 4.1 (B) | `thmB : Q2Data → DData → ℤX ≅ ℤY` | `ThmB` (`XY.thmB`) | done |
| §4 Thm B for `σ^j` | iterate with `act ∘ σ^j` | `PBases` (`ringEquiv_succ`, `Q2Data.comp`) | done |
| §5 Prop. 5.1, Cor. 5.3, Lemma 5.5 | non-isomorphism criterion | `XY` | done |
| §6 Lemmas 6.2, 6.3, Constr. 6.4, Lemma 6.5 (a)(b) | models, `H`, `Q` | `Models`, `HomH`, `GroupQ`, `Field` | done (`k = 𝔽_{q^f}`) |
| §6 Lemma 6.5(c) | (Q2′) for `Q(Diego)` | `IdemE` (`q2Data`, `q2Data_Deta`) | done |
| §6 Lemma 6.7 (Abar) | semilinear criterion, general `f` | `Adm/Steps` (`step3`) | done |
| §7 Prop. 7.1, Lemma 7.2, Prop. 7.3, Lemma 7.4, Thm 7.5 | `Γ₁` | `Adm/*` | done |
| §7 Thm 7.7 (explicit, with `η`) | `(P̄, Q(ζ, φ_η, Φ₀))` admissible; `X ≇ Y` | `Adm/Final` (`admissible_Deta`, `noniso_Deta`) | done |
| §8 Prop. 8.2 | direct indecomposability of `Q ⋊_τ P` | `Indecomp` (`indecomposable`) | done |
| §8 Thm 8.1 | `Y_i ≇ Y_j`, `ℤY_i ≅ ℤY_j` | `PBases` (`group_bases_of`) | done |
| Theorem A | assembly | `Main` (`Main.theorem_A`, `odd_order_counterexample`, `example_3_53`) | done |
| Remark 8.4 (minimality of `(3, 53)`) | order `≥ 3^16 · 53^60` | `Minimal` (`Minimal.example_3_53_minimal`) | done |
| Palomar | `OddIso.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | `lean/` | done (statements checked by Diego; repository to be made public) |

Deviation (planned): (Q2) is used only through the idempotents `E_k`. Instead of primitive
idempotents of `Z(ℚQ)` (character theory), the formalization takes the idempotents
`ε_H - ε_M` (`H` an `𝔽_q`-hyperplane of `M = Z(Q)`) and `ε_{H'} - ε_Q` (`H' ⊇ M` of index
`q`), which are central, lie in `ℤ_(p)Q`, are orthogonal with sum `1 - ε_Q`, and are permuted
by `P` with stabilizers in `P₁` by the argument of Lemma 6.5(c).
