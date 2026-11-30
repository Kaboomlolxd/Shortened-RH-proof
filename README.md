# Shortened Exposition, Primer, and Polynomial Auxiliary-Level Reduction for the Alpöge–Claude Dirichlet GRH Proof

[![License: CC BY 4.0](https://img.shields.io/badge/License-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/) 
Zenodo: https://zenodo.org/records/24690760

This repository contains a self-contained short exposition, an intuition-first primer and pen-and-paper verification workout, a polynomial auxiliary-level reduction note, and accompanying Lean 4 verification files for the endgame of the Alpöge–Claude proof of the Riemann Hypothesis (RH) and Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions, built on top of the pinned readable Lean 4 development [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.

## Key Highlights & Simplifications

- **Short self-contained endgame (`RH_GRH_Short_Proof.pdf`):** Deduces Dirichlet GRH and RH from three formally verified automorphic estimates (**A**–**C**) of the pinned Lean development, featuring:
  - **Shifted geometric decay** in the spreading step (tightening and simplifying Wolsey's log-potential argument, giving $|t|d_X < 2d_T(\log(1/\delta)+1)$ and $m\mathcal{T}_D \le 36V$ at $\delta = 10/b^4$, or $m\mathcal{T}_D \le 11V$ at the relaxed tolerance $\delta = 1/(x_1^2 b)$).
  - **Fixed-cutoff Siegel–Walfisz reduction** (using only Montgomery–Vaughan Corollary 11.19 in $\psi$-form) and a **streamlined Behrend sphere** construction ($n = \lceil 23/\epsilon_0\rceil$, $H = \lfloor o^{1/n}/(2\ell_0)\rfloor$).
  - **Self-contained analytic endgame:** one-sided Landau criterion plus an elementary quadratic-twist zero-free box via Hadamard's three-lines theorem and Pólya–Vinogradov (without invoking the divisor bound).
  - **Four-factor product-formula determinant comparison** with sign-free cancellation.
- **Expository primer & hand-verification workout (`Alpoge_Claude_RH_Primer.pdf`):** Connects the proof to Chebyshev (1852) and Stepanov (1969), provides conceptual intuition and a parameter cheat sheet, walks through pen-and-paper Hand Checks, and unpacks the local mechanisms behind the automorphic inputs via elementary toy models.
- **Polynomial auxiliary level $\varpi_M^{x^{40}}$ (`Polynomial_Auxiliary_Level.pdf` + `lean_verify/polynomial-grid.patch`):** Lowers the auxiliary completion level from the stretched-exponential $\varpi_M^b$ ($C_{\mathrm{aux}} = 2x_1^2 b^2$, quadratic in $b$) to the polynomial exponent $e = x^{40}$ ($C_{\mathrm{aux}} = x^{80} b L$, linear in $b$), making $C_{\mathrm{aux}}/V \le x^{68}L^{-3}$ independent of $b$, relaxing required spreading precision to $x^{-75}$, and shrinking the index cost per target dimension from $O(V)$ to $O(U\log x) = o(V)$ ($m\mathcal{T}_D \le (2 + 1/\log x)V$).

## Repository Contents

| File / Directory | Description |
| --- | --- |
| [`RH_GRH_Short_Proof.pdf`](RH_GRH_Short_Proof.pdf) ([`.tex`](RH_GRH_Short_Proof.tex)) | Short exposition of the analytic reduction and determinant comparison |
| [`Alpoge_Claude_RH_Primer.pdf`](Alpoge_Claude_RH_Primer.pdf) ([`.tex`](Alpoge_Claude_RH_Primer.tex)) | Expository primer, Chebyshev/Stepanov warm-ups, pen-and-paper workout, and local toy models |
| [`Polynomial_Auxiliary_Level.pdf`](Polynomial_Auxiliary_Level.pdf) ([`.tex`](Polynomial_Auxiliary_Level.tex)) | Quantitative level-reduction calculation at auxiliary level $\varpi_M^{x^{40}}$ |
| [`RH_GRH_Full_Hand_Workout.md`](RH_GRH_Full_Hand_Workout.md) | Markdown companion with full step-by-step pen-and-paper verification |
| [`RH_GRH_Hand_Workthrough.md`](RH_GRH_Hand_Workthrough.md) | Condensed markdown workthrough of the proof and polynomial auxiliary level |
| [`lean_verify/`](lean_verify/) | Exploratory Lean 4 model, Lean Live files, and [`polynomial-grid.patch`](lean_verify/polynomial-grid.patch) targeting `lsernau/grh-lean@72fead102f66` (see [`lean_verify/README.md`](lean_verify/README.md)) |

## Verification Scope

- **Checked by hand in the manuscripts:** All analytic reduction steps (two-cutoff identity, integral Lipschitz and Fubini Laplace transform, Behrend sphere + LTE + Siegel–Walfisz primes, one-sided Landau, quadratic-twist zero-free box) and the determinant engine (signed-height Product Formula, shifted geometric decay, four-factor completion, and Master Cancellation).
- **Imported from Lean 4:** The three automorphic estimates (**A**: short integral source forms & uniform index; **B**: two Hilbert–Schmidt spreading moments & ramified codimension; **C**: twisted chain height & auxiliary completion) are formally kernel-checked in [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
- **Lean patch (`lean_verify/polynomial-grid.patch`):** Targets the same pinned revision to implement the polynomial auxiliary exponent $e = x^{40}$; see [`lean_verify/README.md`](lean_verify/README.md) for instructions to apply and kernel-check it with `lake build` and `leanchecker`.

## Building the PDFs

Each LaTeX source compiles cleanly with two passes of `pdflatex`:

```sh
pdflatex RH_GRH_Short_Proof.tex && pdflatex RH_GRH_Short_Proof.tex
pdflatex Alpoge_Claude_RH_Primer.tex && pdflatex Alpoge_Claude_RH_Primer.tex
pdflatex Polynomial_Auxiliary_Level.tex && pdflatex Polynomial_Auxiliary_Level.tex
```

## License

This work is licensed under the **Creative Commons Attribution 4.0 International License (CC BY 4.0)**. See [`LICENSE`](LICENSE) or https://creativecommons.org/licenses/by/4.0/ for full terms.
