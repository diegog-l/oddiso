module

public import OddIso.Main
public import OddIso.Minimal

@[expose] public section

/-!
# OddIso

Root module of the `OddIso` library: a Lean 4 + Mathlib formalization of Theorem A of
*Infinite families of odd-order groups with isomorphic integral group rings*
(`odd_iso_family.tex` at the root of the repository). The main results are in `OddIso/Main.lean`
(namespace `OddIso.Main`), and the minimality of the example `(3, 53)` in
`OddIso/Minimal.lean`; `Solution.lean` restates them with the exact types of
`Challenge.lean`.
-/
