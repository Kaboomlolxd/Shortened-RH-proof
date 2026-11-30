# Exploratory Lean model of the determinant comparison

This package contains conditional lemmas about the signed-height calculation,
the analytic interfaces, and the proposed polynomial level bounds from an
earlier draft. The revised TeX manuscripts use the pinned
[upstream readable development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
at its established level.

- `short_proof_main_inequality` assumes the two height estimates and the
  rank and index bounds in `ShortProofPackage`.
- `short_proof_implies_critical_line` takes the twist-and-Landau interface
  as a separate hypothesis.
- `equal_rank_constancy` assumes the scalar identity `c₁ * c₂ = ξ`.
- `ScaleTower` checks numerical inequalities under its stated hypotheses.
  Establishing the arithmetic data for a polynomial level is a separate step.

`#print axioms` lists Lean axioms used when proving a declaration. A theorem's
explicit hypotheses are separate from that list.

With the specified Lean toolchain and Mathlib installed, run `lake exe cache get`
and `lake build` from this directory to check the package.

## Polynomial auxiliary level

`polynomial-grid.patch` targets the upstream readable edition at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`. It uses the exponent
`natX ^ 40` for the auxiliary grid and keeps the weight `natB` in the
Weyl bounds. The patch includes the changes to restriction, the auxiliary
triangle, the turns, denominator clearing, and the archimedean norm bounds.

The patched module `New.Determinant.Twist.LongForms` contains
`New.Data.exists_polynomial_grid_auxiliary_data`. It supplies the spanning set,
the bound `exp (x ^ 80 * b * log b)` on conjugate squared norms, and the
scalar and determinant height estimates on the same allowed twist family.
`New.Data.polynomial_grid_completion` applies the rank-independent lattice
comparison. The patched `integral_forms_long` uses it in the chain leading to
the RH and Dirichlet GRH declarations in `Main`.

The added module `New.Reduction.PolynomialGrid` uses the established
spreading theorem at tolerance `(32 * x ^ 75)⁻¹`. It obtains a family on
the actual target space with missing fraction at most `(x ^ 75)⁻¹`. Its
theorem `New.Data.polynomial_grid_remainder_bound` gives the explicit
remainder bound from the appendix for every upstream admissible datum.

The audit file `grh/scripts/PolynomialGridAudit.lean` checks the grid
generator at exponent `natX ^ 40` and the prime-sum inequality. It also
instantiates `q₀ = 18480`, `d = 9239`, and cutoff exponent `1 / 120`,
using the upstream existence theorem for all sufficiently large cutoffs.
The script prints the axioms of these results and of the RH and Dirichlet
GRH declarations.

The companion note `Polynomial_Auxiliary_Level.tex` gives the level change and
the quantitative bounds as a hand calculation using the cited upstream
restriction, exchange, and lift theorems. The patch applies cleanly to the pinned
revision. For an additional machine check, use the pinned toolchain and
Mathlib, apply the patch from the repository root, and run the audit.

```sh
git apply --check /path/to/polynomial-grid.patch
git apply /path/to/polynomial-grid.patch
cd grh
lake build Main +New.Reduction.PolynomialGrid
lake env lean scripts/PolynomialGridAudit.lean
lake env leanchecker Main
lake env leanchecker New.Reduction.PolynomialGrid
```

The standalone [PolynomialGrid_Live.lean](PolynomialGrid_Live.lean) file
checks the numerical restriction threshold, completion cost, and
determinant cancellation in [Lean Live](https://live.lean-lang.org/).
It imports Mathlib. The full construction additionally imports the
pinned GRH project modules.
