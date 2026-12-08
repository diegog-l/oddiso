# Infinite families of odd-order groups with isomorphic integral group rings

* `odd_iso_family.tex`, `odd_iso_family.pdf` — the paper.
* `checks/` — scripts for exact computer checks of some finite computations in the paper
  (the proofs do not use them).
* `lean/` — a Lean 4 + Mathlib formalization of Theorem A of the paper (all proofs complete,
  no `sorry`), in the layout of the [Palomar registry](https://palomar-registry.org/how-to-submit)
  with project path `lean`:
  `lean/Challenge.lean` states Theorem A using Mathlib only; `lean/Solution.lean` restates the
  same statements with the same types and derives them from the library `lean/OddIso/` (root
  module `lean/OddIso.lean`, main results in `lean/OddIso/Main.lean`; the minimality of the
  example `(p, q) = (3, 53)` in `lean/OddIso/Minimal.lean`).
* `docs/AGENTS.md` — instructions for agents working on the formalization (start here);
* `docs/PLAN.md` — the map from the paper to the Lean modules and the status of each part;
  `docs/DEVELOPMENT_LOG.md` — what has been done and what is open.

The paper and the formalization were produced with extensive use of an AI system (Claude); see
the statement on the use of AI and the guide to the formalization at the end of the paper.

## Building

```
cd lean
lake exe cache get
lake build
```

On Windows the library uses `--tstack=262144` (see `lean/lakefile.toml`).

## License

MIT (`LICENSE`); Palomar requires a licence file at the repository root.
