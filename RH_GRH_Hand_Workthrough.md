# A hand walkthrough of the determinant argument for Dirichlet GRH

The short manuscript (`RH_GRH_Short_Proof.tex`) proves a chain of implications from three established automorphic estimates: short and nearly integral forms, two spreading moments, and a determinant-height comparison with auxiliary forms. This note works through the parameter construction, the determinant bookkeeping, the polynomial-level estimates (`Polynomial_Auxiliary_Level.tex`), and the analytic deduction. It states exactly where the theta-lift theorems enter. The arithmetic once those estimates are given is reproducible with ordinary algebra and inequalities. Establishing all of the automorphic estimates from scratch involves substantially more mathematics than the short manuscript.

## 1. What the level \(\varpi_M^b\) means

Choose the split rational primes \(p_0,p_1\). Set \(M=p_0p_1\), and choose \(\varpi_M\in\mathcal O_K\) with \(\varpi_M\overline{\varpi_M}=M\). Work in \(\mathcal O_E\), with \(E=K(\zeta_{q_1})\), and write \(\mathfrak a=(\varpi_M)\). Principal level \(\mathfrak c\) consists of finite integral unitary matrices congruent to the identity modulo the ideal \(\mathfrak c\), in the frames used for the level. An automorphic form at that level is fixed under right translation by this subgroup. The subgroup for \(\mathfrak a^e\) shrinks as \(e\) rises, so invariance under it is a weaker requirement. The modulus deepens at the same chosen places.

| Where the modulus is used | Modulus |
|---|---|
| Untwisted source of the target chain, on \(Y_0\) | \(\mathfrak a\) |
| Lower triangle with the \(m\)-fold twist \(\vartheta\) | \(\mathfrak a Q_\vartheta\) |
| Auxiliary triangle and the definite auxiliary endpoint | \(\mathfrak a^e\) |
| Common modulus for the two grids | \(\mathfrak a^e Q_\vartheta\) |

Here \(Q_\vartheta\) is the product of the places of the finite twist. The common residue ring maps onto each of the two triangle residue rings. The exponent \(e\) is \(b\) in the pinned rewrite and \(x^{40}\) in `Polynomial_Auxiliary_Level.tex`. The scale \(b\) is the weight at the selected archimedean places, defined below. The polynomial change only assigns a smaller exponent to the auxiliary congruence subgroup. The modulus \(q\) in the final Dirichlet GRH statement is a separate integer.

For a small example of the same residue-ring calculation, replace \(\mathcal O_E\) by \(\mathbb Z\), take \(\mathfrak a=(5)\), \(e=3\), and \(Q=(7)\). Then \(875\) reduces to \(35\) and \(125\). The integer \(126\) is \(1\bmod125\) and \(1\bmod5\), while \(6\equiv1\bmod5\) fails the deeper congruence. Every residue modulo \(35\) has \(25\) lifts modulo \(875\). A residue is a unit at one modulus exactly when its lifts are units at the other, since both have prime divisors \(5,7\).

The auxiliary endpoint is on a different unitary space from \(Y_0\). To get a spanning family of target vectors, the rewrite first takes the transposed theta-lift chain down from that endpoint, then restricts along \(Y_0\subset\widetilde Y^0_0=Y_0\oplus\langle1\rangle\) at a suitable real translate and projects. The quantitative restriction theorem says that only the zero vector on \(Y_0\) is orthogonal to all these images. Finite-dimensionality makes the map onto. A short family covers most target directions, and images of auxiliary forms fill the remaining directions with controlled norm and denominators. [Pinned level definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/PathData.lean#L56) · [Pinned surjectivity theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/FirstPath.lean#L347)

Alpöge's original and the readable rewrite share the method of using about \(\sqrt x\) successive theta lifts. The exact \(\varpi_M^b\) grid above is directly documented in the rewrite. The original route I traced uses lattice frames and a comparison of Hermitian lattice slopes. The original files I checked do not establish that Alpöge used this same auxiliary modulus in this role. [Alpöge's remark](https://alpo.ge/remark.pdf) · [Original final theorem route](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean#L7) · [Reconstruction of the original route](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/7bb26c706899e6ca66facfe5fde6b586009c2350/archive/route-notes/RH_Route_Notes.tex#L515)

## 2. Constructing the data for every sufficiently large cutoff

Fix a permissible pair \((q_0,d)\), meaning \(18480\mid q_0\) and \(d\) is prime with \(d\equiv q_0/2-1\bmod q_0\). For example \(q_0=18480,d=9239\). Fix \(0<\epsilon_0<1/100\). Given a large integer \(x\), choose
\[
\begin{gathered}
 W=x^{\epsilon_0/6},\qquad x_1=\lfloor e^W\rfloor,\qquad
 m=2^u\in[\sqrt x,2\sqrt x),\qquad r\in[x^5,3x^5)\text{ a power of }3,\\
 k=r+1-m,\qquad s=22u,\qquad o=m^{22},\qquad
 \ell_0=3^{\lfloor\log_3s\rfloor+4},\\
 A=3\ell_0o,\qquad q_1=q_0A,\qquad q_2=(q_0d)^{s+6},\qquad
 f=\varphi(q_1)=A\varphi(q_0).
\end{gathered}
\]
Here \(q_1\) has the same prime divisors as \(q_0\). The field \(K=\mathbb Q(\sqrt{-d})\) is ramified at \(d\), and \(d\nmid q_1\), so it has trivial intersection with \(\mathbb Q(\zeta_{q_1})\). The embeddings of \(E\) over a fixed embedding of \(K\) are indexed by \(\Phi=(\mathbb Z/q_1\mathbb Z)^\times\). Let \(\Phi_a\) be the fiber of \(+1\bmod q_0\), of size \(A\).

**Select \(B\) places on the \(-1\) fiber.** Set \(n=\lceil 67/\epsilon_0\rceil\) (so \(W^n\ge x^{67/6}>2^{22}x^{11}>o\) eventually) and \(H=\lfloor (o/W)^{1/n}\rfloor\). Then \(H^n\le o/W<(H+1)^n\le(2H)^n\), giving \(o<W(2H)^n\), \(H<W\), and eventually \((2\ell_0H)^n\le o\) (since \((2\ell_0)^n=O((\log x)^n)\le W\)). Encode digit vectors \(\mathbf w\in\{0,\dots,H-1\}^n\) in base \(2\ell_0H\). The squared Euclidean lengths take at most \(nH^2\) values, so pigeonhole gives a sphere \(E_0\subset[0,o)\) of size at least \(H^n/(nH^2)\). If three exponents satisfy
\[
 (c+c')e_2\equiv ce_1+c'e_3\bmod o,\qquad c,c'>0,\quad c+c'\le2\ell_0,
\]
there are no digit carries and both sides are less than \(o\). The middle vector is a strict convex combination of the other two at the same length, forcing all three to coincide.

Set \(g=1+3\ell_0q_0\) and \(\Phi_b=\{-g^e\bmod q_1:e\in E_0\}\). With \(v_0=v_2(q_0)\ge4\), successive squaring gives \(v_2(g^{2^i}-1)=v_0+i\). Thus \(g\) has order \(o=2^s\) modulo \(2^{s+v_0}\), and all chosen places are distinct. Since \(3\ell_0 n2^n\le W^3\) eventually,
\[
 A=3\ell_0o<3\ell_0 W(2H)^n
 \le |E_0|(3\ell_0 n2^n) W H^2\le BW^6,\qquad B=|\Phi_b|.
\]
For the required sparsity, suppose two ratios of elements relative to the same element are \(\pm p^i,\pm p^j\) for \(0<i<j<\ell_0\), modulo the prime-to-\(p\) part of \(q_1\). For odd \(p\), work modulo \(2^{s+v_0}\). Square both identities and cross-raise to get \(2j e_2\equiv2(j-i)e_1+2ie_3\bmod o\). The sphere argument forces all exponents equal, whence \(2^{s+1}\mid p^{2i}-1\). By lifting-the-exponent, \(v_2(p^{2i}-1)=v_2(p-1)+v_2(p+1)+v_2(i)\); since one of \(p\pm1\) is \(2\bmod 4\), this forces \(2^{s+1}\le2i(p+1)\), hence \(2^s\le i(p+1)<\ell_0(5kr+1)<o\), contradicting \(kr=O(x^{10})\) and \(o\ge x^{11}\). For \(p=2\), the ratios are \(1\bmod3\ell_0\), so \(4^i\equiv1\bmod3\ell_0\); the order of \(4=1+3\) is \(\ell_0\) there, contradicting \(0<i<\ell_0\).

**Choose the scale and the primes.** Let \(b\) be the least multiple of \(q_1x_1\) strictly above \(e^{W^6}\), write \(L=\log b\), and put \(a=xb\). Since \(q_1x_1=o(e^{W^6})\), we get \(x^{\epsilon_0}<L<x^{\epsilon_0}+1\) and \(A/B\le W^6<L\). Write \(\kappa(\tau)=b\) on \(\Phi_b\) and \(\kappa(\tau)=a/x_1\) elsewhere. These weights are integers. For large \(x\), \(\log x_1\ge10^6\log x\), \(L\ge10^6\log x_1\), \(L\ge(\log x_1)^6\), and \(L^{100}\le x\), and \(\log L\) eventually exceeds the fixed bound in the admissible-data theorem.

Choose a fixed \(C>0\) (depending on \(q_0,d,\epsilon_0\)) so \(q_2^2\le W^C\) and \(24mL\le W^C\) eventually. Use Siegel–Walfisz to find primes \(1\bmod q_2^2\) in log intervals \([e^U,e^{U+W}]\) for \(U\in[W,W^C]\): the main term is \(\gg e^{U+W}/((U+W)\varphi(q_2^2))\), while the error \(O_C(e^{U+W}e^{-c_C\sqrt{U+W}})\) decays faster than any fixed power of \(W^{-1}\). Choose \(h_K+1\) disjoint windows in \([10L,11L]\). The primes split in \(K\) since \(4d\mid q_2\), and two prime ideals above distinct primes have the same ideal class. Multiplying one ideal by the conjugate of the other gives a principal ideal \((\varpi_M)\) with \(\varpi_M\bar\varpi_M=M\) and \(20L\le\log M\le22L\).

Write \(\overline\kappa\) for the geometric mean of the weights and \(\mathrm{rd}_E\) for the root discriminant. Choose the additional prime \(N\equiv1\bmod q_2^2\) with log in
\[
 [V_*,V_*+W],\qquad
 V_*=m\log\bar\kappa+(m-1)\log(M\mathrm{rd}_E/(2\pi))-\tfrac{15}{2}L.
\]
Here \(b^{1/2}\le\kappa\le b\) and \(1\le\mathrm{rd}_E\le q_1d\le b\), so \(mL/2\le V_*\le24mL\) eventually, and \(W\le\sqrt L\). The same prime estimate applies, and \(N\equiv1\bmod4\) is a sum of two squares, hence \(N=z\bar z\) with \(z\in\mathbb Z[i]\subset\mathcal O_E\). [Admissible-data definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L77)

## 3. Compute the two-cutoff identity

Let \(\chi_d(n)=(n/d)\) and \(\lambda_{d,q}(n)=\mathbf 1_{n\equiv1\bmod q}\Lambda(n)(1-\chi_d(n))\). Define
\[
 R_{d,q}(y)=\sum_{n\le y}\lambda_{d,q}(n)(1/n-1/y)-\frac{\log y}{\varphi(q)}-c_{d,q},
\]
where the constant is the regularized Dirichlet series at \(1\), computed in Section 7. Put \(v_z(n)=(a/n-a/z)_+\), and let \(u(t)\) be the residue \(t\bmod q_1\) for units and \(1\) otherwise. The sum of interest is \(\mathcal T_D=\sum_{\tau\in\Phi_a}(S(a,\tau)-C_0)\), where
\[
 S(y,\tau)=\sum_{n\le a}\lambda_{d,1}(n)(y/n-\kappa(u(-n)\tau))_+,\qquad
 C_0=a\left(\log a-\frac1f\sum_{\tau\in\Phi}\log\kappa(\tau)+c_{d,1}\right).
\]
Every place must carry a large positive integer weight, so we place a huge background cutoff \(x_1\) everywhere (killed by classical PNT) and bump the weight up to \(a/x=b\) only on \(\Phi_b\) in the \(-1\bmod q_0\) fiber. If \(n\equiv1\bmod q_0\), multiplication by \(u(-n)\) maps \(\Phi_a\) bijectively onto the \(-1\) fiber, switching exactly \(B\) terms to \(v_x(n)\); other \(n\) stay at \(v_{x_1}(n)\). Since \(f^{-1}\sum_\Phi\log\kappa=\log(a/x_1)-(B/f)\log(x/x_1)\) and \(A/f=1/\varphi(q_0)\), the main terms cancel identically to give
\[
 \boxed{\mathcal T_D/a=
 B\bigl(R_{d,q_0}(x)-R_{d,q_0}(x_1)\bigr)+A R_{d,1}(x_1).}
\]

## 4. The three automorphic inputs, then the rank calculation

Use \(U=faL^3\), \(V=faL^4\), \(Y=m\mathcal T_D\), and
\[
 \Omega=\frac{2\pi}{\mathrm{rd}_E}\exp(-1-c_{d,1}),\qquad
 H=mk\sum_{\tau\in\Phi}\bigl(\log(\kappa(\tau)!)+\kappa(\tau)\log(M/\Omega)-S(\kappa(\tau),\tau)\bigr).
\]
For \(y=\kappa(\tau)\le b\), only \(n\le x_1\) contributes to \(S(y,\tau)\) because the smallest \(\kappa\) is \(a/x_1\). From \(\sum_{n\le h}\Lambda(n)\lfloor h/n\rfloor=\log(h!)\) and \(\lfloor h/n\rfloor\ge h/(2n)\), we have \(\sum_{n\le h}\Lambda(n)/n\le2\log h\), so \(S(y,\tau)\le4y\log x_1\le yL\). Since \(M\ge b^{20}\) and \(\Omega=O_d(1)\) from above, \(\log(M/\Omega)\ge19L\) eventually, proving \(H\ge0\).

Let \(X\) be the full source of dimension \(d_X>0\), \(S\subset X\) its ramified subspace of dimension \(d_S\), and \(Y_T\) the good target of dimension \(d_T\). Let \(G\) be the finite level group and \(\rho\) its unitary representation on the ambient space containing \(Y_T\). Let \(Q_T\) be the orthogonal projection to \(Y_T\) and \(\Pi\) the scaled Poincaré map. The normalized translates \(P_g\) have the same images as \(Q_T\rho(g)\Pi|_S\). On \(Y_T\), write \(\Theta_\vartheta\) for the \emph{injective} chain of theta lifts with twist \(\vartheta\) (so \(Z(\vartheta)=\det(\Theta_\vartheta^*\Theta_\vartheta)>0\)).

1. **Short forms and denominators.** Integral source vectors \(\phi\) whose translates \(P_g\phi\) have lifted, conjugate squared norms at most \(\exp(H-Y+V)\) span \(S\). For a family made from any fixed set \(t\) of translates of integral source vectors, the index is at most \(\Delta=2|t|d_S U\): for each finite identification \(\iota\) above \(\ell\), a single row matrix clears the short family for every twist allowed at \(\ell\), with determinant valuation at most \(e_\ell\) and \(\sum_{\ell\in F} e_\ell\log\ell\le\Delta\) for every finite set \(F\). [Norm theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L254) · [Index theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L373)
2. **Spreading.** For every \(Z\subset X\), \(\|Q_T\Pi\,\mathrm{pr}_Z\|_{\mathrm{HS}}^2\ge \dim Z-5d_X/b^4\). The averaged second moment satisfies \(d_T\sum_{g\in G}\|\Pi^*\rho(g)\Pi\|_{\mathrm{HS}}^2\le |G|(1+9/b^4)d_X^2\). The ramified codimension is at most \(b^{-8}d_X\). The good projection commutes with \(\rho\). [Moments](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L253) · [Ramified codimension](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L425)
3. **Lift determinants and auxiliary forms.** Choose twists \(\vartheta_\iota\) on the single-lift theorem's common family, allowed at their respective primes. Each single-lift inverse determinant ratio has height at most \(d_T(V-H)/m\); adding \(m\) heights and the chain scalar \(d_T b\) bounds the height of \(Z(1)/Z(\vartheta_\iota)\) by \(d_T(b+V-H)\). The auxiliary spanning vectors have conjugate squared norms at most \(e^{C_{\rm aux}}\), with \(C_{\rm aux}=2x_1^2b^2\) at the pinned level, and become integral at allowed primes after multiplying by a nonzero \(\gamma(\vartheta)\) with \(\gamma(1)=1\) and height of \(|\gamma(\vartheta_\iota)|^{-2}\) at most \(b\) (where \(|\gamma|^2=\gamma\bar\gamma\in\mathbb C\)). [Auxiliary forms and inverse-ratio estimates](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L59)

**Calculate the rank by shifted geometric decay.** Applying input 2 to \(Z=\ker(Q_T\Pi)\) gives \(d_T\ge(1-5/b^4)d_X>\frac12 d_X\) (for \(b\ge2\)), so \(d_T>0\), \(d_X<2d_T\), and \(0<1-\frac{d_X}{2d_T}\le e^{-d_X/(2d_T)}\). Given the span \(F\subset Y_T\) so far, put \(\alpha=\dim F/d_T\), \(R=d_T-\dim F=(1-\alpha)d_T\), and \(A_g=\rho(g)\Pi\Pi^*\rho(g)^*\). Trace cyclicity gives \(\|\sum_g A_g\|_{\rm HS}^2=|G|\sum_g\|\Pi^*\rho(g)\Pi\|_{\rm HS}^2\). By Cauchy–Schwarz on \(\operatorname{tr}(\mathrm{pr}_F\sum_g A_g)\) and AM–GM, some \(g\in G\) gives
\[
 \|\mathrm{pr}_F\rho(g)\Pi\|_{\rm HS}^2
 \le d_X\sqrt{\alpha(1+9/b^4)}
 \le \tfrac12d_X(1+\alpha+9/b^4).
\]
Applying input 2 to the preimage \(Z=(Q_T\rho(g)\Pi)^{-1}(F)\) bounds \(\dim Z\le d_X((1+\alpha)/2+19/(2b^4))\). Hence for any \(\delta\in[10/b^4,1)\), adjoining \(Q_T\rho(g)\Pi(X)\) drops \(R\) by at least
\[
 \Delta R\ge d_X\left(\frac{R}{2d_T}-\delta\right)=\frac{d_X}{2d_T}(R-2\delta d_T).
\]
Set \(\widetilde R=R-2\delta d_T\). While \(\widetilde R>\delta d_T\) (i.e., \(R>3\delta d_T\)), \(\Delta R>\frac12\delta d_X>0\) (so every step adjoins a strictly new \(g\notin t\)) and \(\widetilde R_{\rm new}\le(1-\frac{d_X}{2d_T})\widetilde R\le e^{-d_X/(2d_T)}\widetilde R\). At the stopping step \(k=|t|\), we have \(R_k\le 3\delta d_T\), and if \(k\ge 1\) then \(\delta d_T<\widetilde R_{k-1}\le e^{-(k-1)d_X/(2d_T)}d_T\) gives \((k-1)d_X<2d_T\log(1/\delta)\) (also trivial for \(k=0\)). Adding \(d_X<2d_T\) yields
\[
 |t|\,d_X < 2d_T\bigl(\log(1/\delta)+1\bigr),
 \qquad
 \frac{d_T-\dim\sum_{g\in t}P_g(S)}{d_T}\le 3\delta + 2b^{-8}\bigl(\log(1/\delta)+1\bigr).
\]
At \(\delta=10/b^4\), \(\log(b^4/10)+1=4L+1-\log 10<4L\), so \(|t|d_X<8d_T L\), the ramified loss is at most \(8b^{-8}Ld_T\le b^{-4}d_T\) for all \(b\ge2\) (as \(8\log b\le b^4\)), and input 1 lets us extract a basis of \(n\) short vectors with \(n'=d_T-n\le 31d_T/b^4\).

## 5. Put both bounds on one determinant

Axiom Math’s §2.1 gives an integer model for the sign of the final inequality. If \(D\) is a nonzero integer and \(\prod_p p^{g_p}\) divides it, the cofactor has absolute value at least one. Hence \(\log|D|-\sum_p g_p\log p\ge0\). In the determinant calculation below, the product formula supplies this inequality, and Hadamard bounds the size at infinity. Both estimates must use the same columns. If one basis changes by a matrix \(B\), the ratio picks up \(|\det B|^2\) or its reciprocal. Using the same basis cancels this factor. The period formula then matches the archimedean main term to the one from finite divisibility, leaving the prime remainder. [Axiom Math, pp. 5–7][axiom-cm] · [Liu, Lemma 25.1, p. 181][liu-cm]

Choose \(n'\) auxiliary vectors completing the \(n\) short vectors to a basis \(w\) of \(Y_T\). Let \(W_0\) be the basis matrix in fixed orthonormal coordinates. Then
\[
 \mathcal G(\vartheta):=\det\operatorname{Gram}(\Theta_\vartheta w)
 = Z(\vartheta)|\det W_0|^2>0,\qquad
 \mathcal G(\vartheta)/\mathcal G(1)=Z(\vartheta)/Z(1).
\]
At infinity, every conjugate of \(\mathcal G(1)\) is bounded by \(\exp(c+n'C_{\rm aux})\) with \(c=n(H-Y+V)\): applying \(\sigma\in\operatorname{Aut}(\mathbb C)\) produces a mixed Gram matrix in the \(\sigma\) and \(\mathrm{conj}\circ\sigma\circ\mathrm{conj}\) coordinate systems, whose determinant is bounded by exterior Cauchy–Schwarz and Hadamard. Thus the constant family \(\mathcal G(1)^{-1}\) has height budget \(c+n'C_{\rm aux}\) (using \(h=\mathcal G(1)\) as multiplier).

At a finite identification \(\iota\) above \(\ell\), apply the two short-family row matrices at \(\iota\) and \(\bar\iota=\iota\circ\mathrm{conj}\) at the same allowed twist \(\vartheta_\iota\), extended by \(\gamma(\vartheta_\iota)I_{n'}\). The local pairing law makes the mixed Gram matrix integral at \(\iota\); dividing its determinant by \(\overline{\det U_{\bar\iota}}\,\det U_\iota\) gives
\[
 \big|\,|\gamma(\vartheta_\iota)|^{2n'}\mathcal G(\vartheta_\iota)\,\big|_\iota
 \le \ell^{2e_\ell},
\]
so this family has height budget \(2\Delta\) (with multiplier \(h=1\)).

Here a height budget \(C\) means a single nonzero multiplier \(h\), \(\log|\sigma h|\le a_\infty\) at all conjugates, and nonnegative finite allowances \(h_\ell\ge0\) with \(\log|h u_\iota|_\iota\le h_\ell\log\ell\) and \(a_\infty+\sum_{\ell\in F}h_\ell\log\ell\le C\) for every finite set \(F\). Products add budgets, and for the constant family \(1\) the rational product formula applied to \(N_{\mathbb Q(h)/\mathbb Q}(h)\) forces \(C\ge0\). Multiplying four families whose product is identically \(1\):
\[
 1 \;=\; \underbrace{\mathcal G(1)^{-1}}_{\le\, c+n'C_{\rm aux}}
   \cdot \underbrace{|\gamma(\vartheta_\iota)|^{2n'}\mathcal G(\vartheta_\iota)}_{\le\, 2\Delta}
   \cdot \underbrace{|\gamma(\vartheta_\iota)|^{-2n'}}_{\le\, n'b}
   \cdot \underbrace{\frac{Z(1)}{Z(\vartheta_\iota)}}_{\le\, d_T(b+V-H)}
\]
immediately yields
\[
 \boxed{0\le c+2\Delta+n'(C_{\rm aux}+b)+d_T(b+V-H).}
\]
[Local pairing for the target](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L62) · [Determinant comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L477)

At the pinned level, \(\Delta/d_T=2|t|d_SU/d_T\le16UL=16V\), and
\[
 \frac{n'}{d_T}(C_{\rm aux}+b)
 \le\frac{31}{b^4}(2x_1^2b^2+b)
 =62x_1^2/b^2+31/b^3<1
\]
eventually, by \(x_1^{10^6}\le b\). Substituting \(c=n(H-Y+V)\), \((n-d_T)H\le0\), \(n\le d_T\), and \(b+1\le V\), we get
\[
 nY \le (n-d_T)H + (n+d_T)V + 2\Delta + d_T(b+1) \le (2+32+1)d_TV = 35d_TV.
\]
Dividing by \(n>0\) first and using \(n/d_T\ge1-31/b^4\ge35/36\) gives \(Y\le \frac{35d_T}{n}V\le 36V\le faL^5\) once \(L\ge36\) (with no case split on the sign of \(Y\)). (Even at this established level, taking \(\delta=1/(x_1^2 b)\gg 10/b^4\) gives \(n'/d_T\le 4/(x_1^2 b)\), completion cost \(\le 9bd_T\ll d_T V\), \(|t|d_X<2.02 d_T L\), and \(Y\le 11V\).)

## 6. Work through the polynomial auxiliary exponent

Lowering the auxiliary exponent from \(b\) to \(e=x^{40}\) drops \(C_{\rm aux}\) from \(2x_1^2b^2\) (quadratic in \(b\)) to \(x^{80}bL\) (linear in \(b\), matching \(V\ge x^{12}bL^4\)). Because \(C_{\rm aux}/V\le x^{68}L^{-3}\) becomes independent of the stretched-exponential scale \(b\), shifted geometric decay needs only a polynomial tolerance \(x^{-75}\) instead of a stretched-exponential one (such as \(1/(x_1^2b)\) or \(b^{-4}\)), giving \(n'C_{\rm aux}/(d_TV)\le x^{-7}L^{-3}=o(1)\) and dropping the index cost per target dimension from \(O(V)\) to \(O(U\log x)=o(V)\). See `Polynomial_Auxiliary_Level.tex` for the companion writeup.

Put \(e=x^{40}\), \(w=\log x\), \(n_*=2(k+m(5r+1))\), and \(B_*=br^4\). For sufficiently large \(x\ge10^4\) we have
\[
 m\le x,\quad n_*\le x^6,\quad B_*+20b\le2bx^{21},\quad
 f\le q_1\le x^{12},\quad \log M\le22L,\quad
 \max(\log d,\log q_1,|\log(1/\Omega)|)\le L,
\]
along with \(b\ge x^{100}\), \(\log B_*\le2L\), \(L\ge(10^6w)^6\), and \(V\ge x^{12}bL^4\).

**Restriction and transport.** For \(|\varpi_M^e|=M^{e/2}\) to exceed \(\beta^{20r^4(f+1)(3r+2)}\) (\(\beta=M^{x/2}\)), it suffices that \(e\ge20xr^4(f+1)(3r+2)\le32400x^{38}\le x^{40}\). The reduction \(\mathcal O_E/(\mathfrak a^eQ_\vartheta)\to\mathcal O_E/(\mathfrak aQ_\vartheta)\) preserves prime support, so the ratio of \(\mathrm{GL}_n\) orders is \(M^{f(1-e)n^2}\), independent of \(Q_\vartheta\), and the square laws transport the pairing with scalar \(|\gamma(\vartheta)|=(\mathrm{Nm}\,Q_\vartheta)^{u/2}\prod T_{ij}(\vartheta)\). [Restriction threshold](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean#L718) · [First-column factor](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean#L88) · [Turn law](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/Turns.lean#L752)

**Clear the finite denominators.** Multiplying the middle flip factor \((M^e q_1)^{fm(B_*+20b)}\) by the \(2m\) edge gauge factors \((M^e)^{2fn_*^2}(M^ed)^{B_*}\) gives a clearing integer \(N_{\rm clr}\) with
\[
 \log N_{\rm clr}
 \le (46x^{74}b+88x^{65}+46x^{62}b)L
 \le 180x^{74}bL.
\]
[Edge gauge](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L89) · [Middle determinant](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L157)

**Count and bound the archimedean terms.** At \(\vartheta=1\), \(R=\mathcal O_E/\mathfrak a^e\) satisfies \(\log|R|=fe\log M\le22x^{52}L\). The \(4mn_*^2+m^2n_*\le5x^{13}\) matrix choices cost at most \(110x^{65}L\); class counts across \(2m+1\le3x\) nodes cost at most \(69x^{70}L\); jets along \(2m\) edges cost at most \(16x^{50}bL\); middle branching and dual hook factors each cost at most \(6x^{21}bL\); the auxiliary endpoint short basis squared norm costs at most \(600x^{21}bL\). The first four costs (counting branching once) total at most \(201x^{70}bL\). Rescaling by \(N_{\rm clr}\) and the dual hook factor, squaring, adding the endpoint bound, and projecting to the good subspace yields
\[
 \log\|\Theta_1y\|_\sigma^2
 \le \bigl[2(180x^{74}+201x^{70}+6x^{21})+600x^{21}\bigr]bL+x^{99}
 \le 1375x^{74}bL \le x^{80}bL.
\]
Each inverse turn ratio has height at most \(5rx_1\), so \(|\gamma(\vartheta_\iota)|^{-2}\) has height at most \(2m^2(5r)x_1\le30x^7x_1\le x_1^2\le b\). Thus Section 5 applies with \(C_{\rm aux}=x^{80}bL\).

**Insert the new budget via shifted geometric decay.** Run Section 4's shifted geometric decay with \(\delta=\frac16x^{-75}\ge10/b^4\) (no separate covering theorem needed). Since \(\log(6x^{75})+1\le76w\), we get \(|t|d_X<152wd_T\), ramified loss at most \(152wb^{-8}d_T\le\frac12x^{-75}d_T\), hence \(n'/d_T\le x^{-75}\) and \(\Delta\le304wUd_T\). Dividing the extra terms in \(nY\le(n+d_T)V+2\Delta+d_Tb+n'(C_{\rm aux}+b)\) by \(d_TV\) gives
\[
 \frac{2\Delta}{d_TV}\le\frac{608w}{L}\le\frac{1}{4w},\qquad
 \frac{b+x^{-75}(x^{80}bL+b)}{V}\le x^{-12}L^{-4}+x^{-7}L^{-3}+x^{-87}L^{-4}\le 3x^{-7}\le\frac{1}{4w}.
\]
Thus \(nY\le4d_TV\) (sharply \((2+\frac{1}{2w})d_TV\)), so dividing by \(n>0\) first immediately gives \(Y\le5V\le faL^5\) (sharply \((2+1/\log x)V\)). The associated Lean patch has not been kernel-checked in this audit; the route at exponent \(b\) in Section 5 already supplies the bound needed below.

## 7. Convert the determinant inequality to a one-sided prime estimate

Write \(A_q(t)=\sum_{n\le t}\lambda_{d,q}(n)\) and \(E_q(t)=A_q(t)-t/\varphi(q)\). Using \(1/n-1/y=\int_n^y t^{-2}\,dt\) gives the purely algebraic identity
\[
 R_{d,q}(y)=\int_1^y E_q(t)t^{-2}\,dt-c_{d,q}.
\]
Since \(0\le A_q(t)\le 2t\log t\) and \(0\le t/\varphi(q)\le t\), we have \(|E_q(t)|\le 2t\log(2t)\) for all \(t\ge1\), so for **all** real \(1\le u\le v\),
\[
 \bigl|R_{d,q}(v)-R_{d,q}(u)\bigr|=\left|\int_u^v E_q(t)t^{-2}\,dt\right|\le\frac{2\log(2v)}{u}(v-u)
\]
(giving \(4\log(2y)/y\) when rounding \(y\ge2\) to \(\lfloor y\rfloor\)). By the classical PNT in progressions, \(E_q(t)=O_{d,q}(t e^{-c\sqrt{\log t}})\). Partial summation gives \(G_{d,q}(s)=s\int_1^\infty E_q(t)t^{-s-1}\,dt\) for \(\Re s>1\), so \(c_{d,q}=\int_1^\infty E_q(t)t^{-2}\,dt\) and
\[
 R_{d,q}(y)=-\int_y^\infty E_q(t)t^{-2}\,dt=O_{d,q}\big(e^{-c'\sqrt{\log y}}\big).
\]
At \(y=x_1\), \(\sqrt{\log x_1}\asymp x^{\epsilon_0/12}\), so \(|R_{d,q_0}(x_1)|+(A/B)|R_{d,1}(x_1)|=o(x^{-2})\). Dividing the two-cutoff identity by \(aB\) and inserting \(m\mathcal T_D\le faL^5\) gives
\[
 R_{d,q_0}(x)\le\frac{\varphi(q_0)L^6}{m}+O(x^{-2})=O_{d,q_0,\epsilon_0}(x^{-1/2+6\epsilon_0}),
\]
and rounding extends this to \(R_{d,q_0}(y)\le y^{-1/2+\varepsilon}\) for all sufficiently large real \(y\) (taking \(6\epsilon_0<\varepsilon\)).

## 8. Compute the poles and choose a good quadratic twist

With \(D_\psi(s)=(s-1)L(s,\psi)\) for principal \(\psi\) and \(L(s,\psi)\) otherwise, \(G_{d,Q}(s)=\frac1{\varphi(Q)}(\sum_{\psi\bmod Q}[\frac{D'_{\psi\chi_d}}{D_{\psi\chi_d}}-\frac{D'_\psi}{D_\psi}](s)-1)\). Substituting \(y=e^v\) and applying Fubini directly to \(R_{d,Q}(y)=-\int_y^\infty E_Q(t)t^{-2}\,dt\) for \(\Re s>1\) yields in one line
\[
 F(s)=\int_0^\infty R_{d,Q}(e^v)e^{(1-s)v}\,dv
     =-\int_1^\infty E_Q(t)t^{-2}\!\left(\int_1^t y^{-s}\,dy\right)\!dt
     =\frac{G_{d,Q}(s)/s-c_{d,Q}}{s-1}.
\]
In \(\Re z>0\), \(z\ne1\), the only possible poles are simple with
\[
 \operatorname{Res}_{s=z}F(s)=\frac{n_Q(z)-n_{Q,d}(z)}{\varphi(Q)z(1-z)}.
\]

Now suppose some \(L(s,\chi)\) modulo \(q\) has a zero \(\rho\) with \(1/2<\Re\rho<1\). Choose \(1/2<\beta<\Re\rho\), \(Q=18480q\), \(a_0=Q/2-1\bmod Q\), and \(H_0'=|\Im\rho|\). Take \(\delta=(\beta-1/2)/9\), \(w_{j_0}(y)=y^{j_0}e^{-\pi y^2}\), \(\theta_c(u)=u^{1/2}\sum_{n\ge1}c(n)w_{j_0}(nu)\), \(g_{j_0}(s)=\frac12\pi^{-(s+j_0)/2}\Gamma((s+j_0)/2)\), and \(J(c,T)=\int_{1/T}^\infty(|\theta_c(u)|+|\theta_{\mu c}(u)|)\,du/u\).

For primitive nonprincipal \(\psi\) of conductor \(q'\), Poisson summation gives \(|\theta_\psi(u)|=|\theta_\psi(1/(q'u))|\), so splitting at \(u=(q')^{-1/2}\) bounds \(g_{j_0}(s)L(s,\psi)\) on the entire strip \(\frac12\le\Re s\le2\) (by \(2J(\psi,T)\) on \(\Re s=1/2\) for \(T\ge\sqrt{q'}\)), while \(M_T(s)=\int_{1/T}^\infty\theta_{\mu\psi}(u)u^{s-1/2}\,du/u\) is bounded on the strip (by \(J(\psi,T)\) on \(\Re s=1/2\)) and \(g_{j_0}\) decays exponentially in \(|\Im s|\). Thus \(F_T(s)=g_{j_0}(s)L(s,\psi)M_T(s)-g_{j_0}(s)^2\) is holomorphic and bounded on \(\frac12\le\Re s\le2\), satisfies \(|F_T(s)|\ll T^{-1}\) on \(\Re s=2\), and if \(J\le T^{2\delta}\) satisfies \(|F_T(s)|\ll T^{4\delta}\) on \(\Re s=1/2\). Three-lines gives \(|F_T(s)|\ll T^{-2\delta}\) on \([\beta,2]\times[-H_0',H_0']\), whereas a zero forces \(F_T(s)=-g_{j_0}(s)^2\) bounded away from \(0\); hence a zero forces \(J>T^{2\delta}\) for large \(T\).

With \(b_v(n)=(-v/n^\circ)\) and \(|\alpha(n)|\le1\), expanding \(\sum_{v\le T^2}|\theta_{\alpha b_v}(u)|^2\): square \((nm)^\circ\) contributes \(O_\delta(T^2u^{-2\delta}(nm)^{-1/2-\delta})\); nonsquare \((nm)^\circ\) makes \(v\mapsto b_v(nm)\) a \(\pm1\)-multiple of a nonprincipal character mod \((nm)^\circ\), so Pólya–Vinogradov (reducing to its primitive character costs at most \(\tau((nm)^\circ)\ll_\delta(nm)^{\delta/4}\)) bounds the \(v\)-sum by \(O_\delta((nm)^{1/2+\delta/2})\), giving \(O_\delta(T^2u^{-2\delta}(nm)^{-1-\delta/2})\). Summing over \(m,n\), applying Cauchy–Schwarz in \(v\), adding \(\mu\alpha\), and integrating over \(u\ge1/T\) gives \(\sum_{v\le T^2}J(\alpha b_v,T)\ll_\delta T^{2+\delta}\). For primes \(d\equiv a_0\bmod Q\) (\(d\equiv7\bmod8\)), quadratic reciprocity gives \(\chi_d=b_d\). Taking \(T=\sqrt{QX}\) for \(d\le X\) bounds the number of exceptional primes by \(O_{Q,H_0',\delta}(X^{1-\delta/2})\), whereas PNT in progressions supplies \(\sim X/(\varphi(Q)\log X)\) candidates, leaving infinitely many good \(d\). [Proof of the good-twist estimate in the pinned development](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean)

## 9. Apply Landau's argument and finish

For the permissible pair \((Q,d)\) just chosen, take \(\varepsilon=\beta-1/2\) in Section 7 so \(e^v R_{d,Q}(e^v)\le e^{\beta v}\) eventually, and since \(R_{d,Q}(e^v)\) is bounded on \([0,\infty)\), pick \(K\ge1\) so \(K e^{\beta v}-e^vR_{d,Q}(e^v)\ge0\) for all \(v\ge0\). Its Laplace transform \(P(s)=K/(s-\beta)-F(s)\) converges absolutely on \(\Re s>1\) (so its abscissa satisfies \(\alpha\le 1\)). If \(\alpha>\beta\), positivity gives \(\operatorname{Res}_{s=\alpha}P(s)\in\mathbb R_{\ge0}\) while \(\operatorname{Res}_{s=\alpha}F(s)\ge0\) (from \(n_{Q,d}=0\) on \((\beta,1)\) and regularity for \(u\ge1\)), forcing \(P\) holomorphic at \(\alpha\). Expanding \(P\) at \(u=\alpha+r/2\) with nonnegative derivatives \((-1)^k P^{(k)}(u)\) and applying monotone convergence converges the Laplace integral at \(\alpha-r/2\), contradicting \(\alpha\). Thus \(F\) is holomorphic on \(\Re s>\beta\), forcing \(n_Q(\rho)=0\) since \(n_{Q,d}(\rho)=0\)—contradicting that the induced character mod \(Q\) retains the zero at \(\rho\). The functional equation reflects \(0<\Re s<1/2\), and modulus \(1\) gives RH.

*(For a complete line-by-line, zero-skipped-steps pen-and-paper verification of every algebra step, edge case, and numerical check—including a concrete worked cutoff—see `RH_GRH_Full_Hand_Workout.md`.)*

## 10. Where the automorphic inputs come from

- **Short forms and index.** A seesaw identity turns the lift of a Poincaré image into a composite lift on the source. The archimedean jet estimates produce the prime-sum term in its size, and an explicit normalization cancels the sum of local gains from the norm bound. At the finite places, the elementary-divisor estimates control the codimension of the sublattices that clear the lifted vectors. [Short-form proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L254) · [Local elementary divisors](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean)
- **Moments.** The Poincaré inner products unfold into local amplitude blocks. One controls the first moment after discarding a small share of bad types. For the second moment the dimension bound is obtained on the definite space, where class counts and formal degrees occur in the same normalization. [Amplitude blocks and moments](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean)
- **One lift and the chain.** For one lift, \(Z_j(\vartheta)D_\vartheta'=C R_\vartheta^{d_T}\) with \(R_1=1\) and \(C\) independent of \(\vartheta\) gives \(Z_j(1)/Z_j(\vartheta)=(D_\vartheta'/D_1')R_\vartheta^{-d_T}\). Spanning integral tuples control the finite denominator, eigenvalue bounds control conjugates at \(\vartheta=1\), and the inverse Hecke factor supplies the negative main term \(-d_T H/m\). [Single-lift comparison identity and height](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L729) · [Chain factorization](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L180)

## 11. What follows over number fields

**Two consequences of the Dirichlet result in §9.** For a finite abelian extension \(K/\mathbb Q\), let \(G=\operatorname{Gal}(K/\mathbb Q)\) and identify its characters with primitive Dirichlet characters. Artin factorization gives \(\zeta_K(s)=\prod_{\psi\in\widehat G}L(s,\psi)\). For example, \(\zeta_{\mathbb Q(\sqrt5)}(s)=\zeta(s)L(s,\chi_5)\), where \(\chi_5\) is the quadratic character modulo \(5\). The factors are holomorphic in the open strip, so their zeros give exactly the zeros of the product there, with multiplicities added. Conversely, a primitive Dirichlet character of conductor \(q\) occurs in the factorization for \(\mathbb Q(\zeta_q)\). Thus the cyclotomic cases alone recover the zero statement of §9. A second consequence comes from the idele class group of \(\mathbb Q\). Every continuous unitary Hecke character of \(\mathbb Q\) is a primitive Dirichlet character times \(|\cdot|^{-it}\) in idelic notation. Its \(L\)-function is \(L(s-it,\chi)\), and a vertical translation preserves the real part of every zero. [Axiom Math, Prop. 6.1, pp. 66–67][axiom-cm] · [Liu, Thm. 1.3(a) and §27][liu-cm]

**What requires a new determinant comparison.** Both papers state that every zero of \(\zeta_K\) in \(0<\Re s<1\) has real part \(1/2\) for every totally real or CM field \(K\). A CM field is a totally imaginary quadratic extension of a totally real field. Both also cover finite-order Hecke characters \(\eta\) over a totally real field \(k\) when the signs \(\eta_v(-1)\) agree at every real place. The sign condition has a field-theoretic meaning. The cyclic extension cut out by \(\eta\) is totally real when all signs are positive and CM when all are negative. For example, \(\mathbb Q(\sqrt[4]{5})/\mathbb Q(\sqrt5)\) has real embeddings above one real place and complex embeddings above the other. Its quadratic character has mixed signs and falls outside this criterion. [Axiom Math, Thms. 1.1, 1.3–1.4][axiom-cm] · [Liu, Thms. 1.1–1.2][liu-cm]

- **Axiom Math** works over \(k\) with \(F=k(\sqrt{-\delta})\). The averaged Colmez formula supplies the archimedean period needed for cancellation. The odd-prime and dyadic Brumer–Stark inputs bound Selmer terms in the error. Given a candidate zero, the paper chooses a quadratic twist that controls cancellation in the residue formula, as in §8 above. It also obtains the result for every Dirichlet norm pullback \(\chi\circ N_{K/\mathbb Q}\) over totally real and CM fields. Appendix A reports seven Lean half-plane theorems deduced using three added axioms (Colmez and the two Brumer–Stark inputs). Cureton–Thorner’s \(\Re s>31/32\) theorem enters through an imported Lean proof. [Axiom Math, §§1.2–1.3, Thm. 5.7 and App. A][axiom-cm]
- **Liu** keeps the one-dimensional elliptic CM period. An integral trace decomposition pulls the elliptic theta calculations into a larger CM field. A quadratic large sieve allows a new prime \(d\in[x/2,x]\) at each cutoff. Uniform comparison bounds let Liu remove the twist before applying Landau to the remainder of \(\zeta_K\) for the fixed Galois working field. Its residue at a zero \(\rho\) is \(\operatorname{ord}_\rho\zeta_K/[\rho(1-\rho)]\), positive at every real zero in the strip. This explains why §8’s subtraction of twisted zero multiplicities disappears from Liu’s last step. Adopting that shortcut here would require the constants and the cutoff threshold in §7 to hold uniformly as \(d\) varies with \(x\). [Liu, §§3.1, 8.2–8.4, 21–25][liu-cm]

Liu also deduces that an Artin factor has neither a zero nor a pole off the critical line in the open strip when its finite Galois splitting field is totally real or CM. For the standard representation of the \(S_3\) splitting field of \(X^3-4X+2\), Liu proves in addition that every Dirichlet twist is entire. Over a CM base \(F\), Liu’s finite-order Hecke criterion is a norm pullback from a totally even character of \(F^+\). Imaginary norm twists again translate the zeros vertically. For a unitary Weil representation with finite projective image, Liu obtains the same off-line conclusion when its determinant is a finite-order character times an imaginary norm power and removing the scalar norm twist gives a totally real or CM splitting field. [Liu, Thms. 1.2–1.3 and §§26–27][liu-cm]

[axiom-cm]: <C:/Users/Kaboom/Downloads/2611.01389v1.pdf>
[liu-cm]: <C:/Users/Kaboom/Downloads/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf>
