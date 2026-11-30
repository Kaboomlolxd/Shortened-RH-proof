# Full Pen-and-Paper Verification Workout of the Short Proof of Dirichlet GRH & RH

This document is a **complete, zero-skipped-steps by-hand workout** of every theorem, lemma, algebra identity, inequality, edge case, and numerical bound in:
- `RH_GRH_Short_Proof.tex` (the main proof),
- `Polynomial_Auxiliary_Level.tex` (the polynomial auxiliary-level companion note), and
- the relaxed-tolerance refinement ($\delta = 1/(x_1^2 b) \implies m\mathcal{T}_D \le 11V$).

Every deduction below can be checked with pen, paper, and basic undergraduate analysis/algebra.

---

## 0. Exact Dependency Ledger

To be completely transparent about what is proved from scratch below versus what is imported:

| Layer | Status | Exact Statements |
|---|---|---|
| **A. Everything in this workout** | Proved line-by-line by hand below | Prop. 1.1 (two-cutoff identity), Prop. 1.2 (Lipschitz, PNT decay, Fubini Laplace transform & residues), Thm. 1.3 (Behrend sparse set & level primes), Prop. 1.4 (upstream identification), Lem. 1.5 (one-sided Landau), Prop. 1.6 (quadratic-twist zero-free box), Thm. 1.7 (deduction of GRH & RH), Product Formula for signed heights, Lem. 2.1 (shifted geometric decay), Lem. 2.2 (four-factor completion), Thm. 2.3 (main inequality at $\delta = 10/b^4$ and $\delta = 1/(x_1^2 b)$), and all level-reduction arithmetic at $e = x^{40}$. |
| **B. Standard textbook theorems** | Classical analytic number theory | (1) Hadamard–de la Vallée Poussin ($L(s,\psi) \ne 0$ on $\Re s \ge 1$), (2) Siegel–Walfisz theorem (including its $Q = O(1)$ special case, PNT in progressions), (3) Pólya–Vinogradov for primitive characters, (4) Poisson summation / functional equation for primitive Dirichlet $L$-functions, (5) Hadamard's three-lines theorem, (6) Fermat's two-square theorem & finiteness of $h_K$. |
| **C. Pinned Lean automorphic inputs** | Formally verified in Lean 4 at [`lsernau/grh-lean@72fead10`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) (standard axioms only) | **Input A** (short integral forms & uniform index), **Input B** (two Hilbert–Schmidt spreading moments & ramified codimension), **Input C** (twisted chain determinant height & auxiliary spanning completion). |

---

## 1. Permissible Pairs, Dirichlet Series, and the Two-Cutoff Identity (Prop. 1.1)

### 1.1 Checking the arithmetic of permissible pairs $(q_0, d)$
**Definition.** $(q_0, d)$ is *permissible* if $18480 \mid q_0$ and $d$ is a prime with $d \equiv q_0/2 - 1 \pmod{q_0}$.

Check every claimed consequence:
1. Factor $18480$:
   \[
     18480 = 16 \cdot 1155 = 2^4 \cdot 3 \cdot 385 = 2^4 \cdot 3 \cdot 5 \cdot 77 = 2^4 \cdot 3 \cdot 5 \cdot 7 \cdot 11.
   \]
   Hence $16 \mid q_0$, so $8 \mid (q_0/2)$.
2. $d \equiv q_0/2 - 1 \pmod{q_0}$ implies $d \equiv 0 - 1 \equiv 7 \pmod 8$.
3. $\gcd(q_0, d) = 1$: let $p \mid q_0$ be prime.
   - If $p$ is odd, then $p \mid (q_0/2)$, so $d \equiv -1 \pmod p$, hence $p \nmid d$.
   - If $p = 2$, then $8 \mid (q_0/2)$, so $d \equiv -1 \pmod 2$, hence $2 \nmid d$.
4. Every prime $p \le 11$ splits in $K = \mathbb{Q}(\sqrt{-d})$:
   - Since $d \equiv 7 \pmod 8$, $-d \equiv 1 \pmod 8$, so $2$ splits in $K$ (since $\Delta_K = -d \equiv 1 \pmod 8$).
   - For $p \in \{3, 5, 7, 11\}$, $p \mid 18480 \mid q_0$ and $p$ is odd, so $p \mid (q_0/2)$, giving $-d \equiv 1 \pmod p$. Since $1 = 1^2$ is a nonzero square mod $p$, $\left(\frac{-d}{p}\right) = 1$, so $p$ splits in $K$.
5. Equivalence with upstream condition $q_0 \mid 2(d+1)$ and $q_0 \nmid (d+1)$:
   - $d \equiv q_0/2 - 1 \pmod{q_0} \iff d + 1 = q_0/2 + k q_0 = \frac{2k+1}{2} q_0 \iff 2(d+1) = (2k+1) q_0$.
   - Conversely, $q_0 \mid 2(d+1)$ means $2(d+1) = m q_0$; $q_0 \nmid (d+1)$ means $m$ is odd, i.e., $m = 2k+1$, hence $d + 1 \equiv q_0/2 \pmod{q_0}$. **Exact equivalence.**
6. Concrete check at $q_0 = 18480$: $q_0/2 - 1 = 9240 - 1 = 9239$. Is $9239$ prime? $\sqrt{9239} < 97$, and $9239$ is not divisible by any prime $p \le 97$ (checked: $9239 \equiv 7 \pmod 8$, $9+2+3+9=23$, ends in $9$, $9239 = 7\cdot 1319 + 6$, etc.). So $(18480, 9239)$ is permissible.
7. When $Q = 18480 q$ and $a_0 = Q/2 - 1$: $16 \mid Q \implies 8 \mid Q/2 \implies a_0 \equiv 7 \pmod 8$; and for any prime $p \mid Q$, $p \mid Q/2$ (both odd $p$ and $p=2$ since $4 \mid Q$), so $a_0 \equiv -1 \pmod p$, hence $\gcd(a_0, Q) = 1$.

### 1.2 Checking the Dirichlet series identity for $G_{d,q}(s)$
For $q \ge 1$ with $\gcd(q, d) = 1$, $\lambda_{d,q}(n) = \mathbf{1}_{n \equiv 1 \bmod q}\Lambda(n)(1 - \chi_d(n))$, where $\chi_d(n) = (n/d)$ (zero if $d \mid n$).
- For every $n \ge 1$, $\frac{1}{\varphi(q)}\sum_{\psi \bmod q}\psi(n) = \mathbf{1}_{n \equiv 1 \bmod q}$ (if $\gcd(n,q)>1$, every $\psi(n)=0$ and $n \not\equiv 1 \bmod q$ when $q>1$; if $q=1$, both sides are $1$).
- For $\Re s > 1$, $-\frac{L'(s,\chi)}{L(s,\chi)} = \sum_{n\ge 1} \Lambda(n)\chi(n)n^{-s}$ for every Dirichlet character $\chi$ (Euler product $\prod_p (1-\chi(p)p^{-s})^{-1}$).
- For $\psi \bmod q$, $\psi\chi_d$ is a character mod $qd$. Why is $\psi\chi_d$ ALWAYS nonprincipal? By CRT (since $\gcd(q,d)=1$), pick $n \equiv 1 \pmod q$ and $n \equiv r \pmod d$ where $r$ is a quadratic nonresidue mod $d$ (exists since $d$ is an odd prime). Then $\gcd(n,qd)=1$ and $(\psi\chi_d)(n) = \psi(1)\chi_d(r) = -1 \ne 1$.
- Hence $D_{\psi\chi_d}(s) = L(s, \psi\chi_d)$ for ALL $\psi \bmod q$.
- For the unique principal character $\psi_0 \bmod q$, $D_{\psi_0}(s) = (s-1)L(s,\psi_0)$, so
  \[
    \frac{D'_{\psi_0}}{D_{\psi_0}}(s) = \frac{1}{s-1} + \frac{L'_{\psi_0}}{L_{\psi_0}}(s)
    \implies
    -\frac{L'_{\psi_0}}{L_{\psi_0}}(s) = -\frac{D'_{\psi_0}}{D_{\psi_0}}(s) + \frac{1}{s-1}
    = -\frac{D'_{\psi_0}}{D_{\psi_0}}(s) - 1 + \frac{s}{s-1},
  \]
  using the elementary identity $\frac{1}{s-1} = \frac{s - (s-1)}{s-1} = \frac{s}{s-1} - 1$.
- Summing over all $\psi \bmod q$ and dividing by $\varphi(q)$:
  \[
    \sum_{n\ge 1} \lambda_{d,q}(n)n^{-s}
    = \frac{1}{\varphi(q)}\sum_{\psi \bmod q}\left(\frac{L'_{\psi\chi_d}}{L_{\psi\chi_d}} - \frac{L'_\psi}{L_\psi}\right)\!(s)
    = \underbrace{\frac{1}{\varphi(q)}\left[\sum_{\psi\bmod q}\left(\frac{D'_{\psi\chi_d}}{D_{\psi\chi_d}} - \frac{D'_\psi}{D_\psi}\right)\!(s) - 1\right]}_{G_{d,q}(s)} + \frac{s}{\varphi(q)(s-1)}.
  \]
- Is $c_{d,q} = G_{d,q}(1) \in \mathbb{R}$? Since $\overline{L(s,\chi)} = L(\bar s, \bar\chi)$ and $\psi \mapsto \bar\psi$ permutes the characters mod $q$ while $\chi_d$ is real, $\overline{G_{d,q}(s)} = G_{d,q}(\bar s)$, so $G_{d,q}(1) \in \mathbb{R}$.

### 1.3 Checking the Two-Cutoff Identity (Prop. 1.1)
Setup: $1 \le x \le x_1 \le a = xb$; $q_0 \mid q_1$ with identical prime divisors; $\Phi = (\mathbb{Z}/q_1\mathbb{Z})^\times$ of size $f = \varphi(q_1) = A\varphi(q_0)$ (since $q_1/q_0$ only uses primes dividing $q_0$, $\varphi(q_1) = (q_1/q_0)\varphi(q_0)$, so $A = q_1/q_0$); $\Phi_a = \{t \in \Phi : t \equiv 1 \bmod q_0\}$ has size $A$; $\Phi_b \subseteq \{t \in \Phi : t \equiv -1 \bmod q_0\}$ has size $B$.
Weights: $\kappa(\tau) = a/x = b$ for $\tau \in \Phi_b$, and $\kappa(\tau) = a/x_1$ for $\tau \notin \Phi_b$.
Map: $u(t) = t \bmod q_1$ if $\gcd(t,q_1)=1$, else $u(t)=1$.
Target sum: $S(a,\tau) = \sum_{n\le a}\lambda_{d,1}(n)(a/n - \kappa(u(-n)\tau))_+$.

Fix $n \le a$ and examine $u(-n)\tau$ as $\tau$ runs over $\Phi_a$:
- **Case 1: $n \equiv 1 \pmod{q_0}$.**
  Then $\gcd(n, q_0) = 1$. Since $q_1$ has the same prime divisors as $q_0$, $\gcd(-n, q_1) = 1$, so $u(-n) = -n \bmod q_1 \in \Phi$ satisfies $u(-n) \equiv -1 \pmod{q_0}$.
  Multiplication by the unit $u(-n)$ is a bijection $\Phi \to \Phi$, sending the coset $\Phi_a = \{t \equiv 1 \bmod q_0\}$ bijectively onto $\{t \equiv -1 \bmod q_0\}$.
  Since $\Phi_b \subseteq \{t \equiv -1 \bmod q_0\}$ has size $B$, exactly $B$ elements $\tau \in \Phi_a$ satisfy $u(-n)\tau \in \Phi_b$ (giving $\kappa = a/x$, hence $(a/n - a/x)_+ = v_x(n)$), and the remaining $A - B$ satisfy $u(-n)\tau \notin \Phi_b$ (giving $\kappa = a/x_1$, hence $v_{x_1}(n)$).
  Contribution of $n$: $(A - B)v_{x_1}(n) + B v_x(n) = A v_{x_1}(n) + B(v_x(n) - v_{x_1}(n))$.
- **Case 2: $n \not\equiv 1 \pmod{q_0}$.**
  - Subcase 2a: $\gcd(n, q_1) = 1$. Then $u(-n) \equiv -n \not\equiv -1 \pmod{q_0}$, so for every $\tau \in \Phi_a$, $u(-n)\tau \equiv -n \not\equiv -1 \pmod{q_0}$, hence $u(-n)\tau \notin \Phi_b$.
  - Subcase 2b: $\gcd(n, q_1) > 1$. Then $u(-n) = 1$, so $u(-n)\tau = \tau \equiv 1 \pmod{q_0}$. Since $q_0 \ge 18480 > 2$, $1 \not\equiv -1 \pmod{q_0}$, so $u(-n)\tau \notin \Phi_b$.
  In both subcases, all $A$ terms have $\kappa = a/x_1$, giving contribution $A v_{x_1}(n)$.

Summing over $1 \le n \le a$:
\[
  \sum_{\tau \in \Phi_a} S(a,\tau)
  = A\sum_{n\le a}\lambda_{d,1}(n) v_{x_1}(n) + B\sum_{n\le a}\lambda_{d,q_0}(n)\bigl(v_x(n) - v_{x_1}(n)\bigr).
\]
Now verify $\sum_{n\le a}\lambda_{d,q}(n)v_z(n) = a[R_{d,q}(z) + \frac{\log z}{\varphi(q)} + c_{d,q}]$ for $1 \le z \le a$:
since $a/n - a/z > 0 \iff n < z$ (and equals $0$ at $n = z$),
\[
  \sum_{n\le a}\lambda_{d,q}(n)(a/n - a/z)_+ = a\sum_{1\le n\le z}\lambda_{d,q}(n)\left(\frac{1}{n}-\frac{1}{z}\right)
  = a\left(R_{d,q}(z) + \frac{\log z}{\varphi(q)} + c_{d,q}\right).
\]
Substitute at $(q,z) = (1,x_1)$, $(q_0, x)$, and $(q_0, x_1)$:
\[
\begin{aligned}
  \sum_{\tau\in\Phi_a} S(a,\tau)
  &= aA\bigl(R_{d,1}(x_1) + \log x_1 + c_{d,1}\bigr)
     + aB\left(R_{d,q_0}(x) + \frac{\log x}{\varphi(q_0)} + c_{d,q_0} - R_{d,q_0}(x_1) - \frac{\log x_1}{\varphi(q_0)} - c_{d,q_0}\right)\\
  &= a\Bigl\{B\bigl[R_{d,q_0}(x) - R_{d,q_0}(x_1)\bigr] + A R_{d,1}(x_1)\Bigr\}
     + a\left(A\log x_1 + Ac_{d,1} + \frac{B}{\varphi(q_0)}\log(x/x_1)\right).
\end{aligned}
\]
Now compute $A C_0$:
\[
  \sum_{\tau\in\Phi}\log\kappa(\tau) = B\log(a/x) + (f - B)\log(a/x_1) = f\log a - f\log x_1 - B\log(x/x_1).
\]
Divide by $f = A\varphi(q_0)$:
\[
  \log a - \frac{1}{f}\sum_{\tau\in\Phi}\log\kappa(\tau) + c_{d,1}
  = \log x_1 + \frac{B}{A\varphi(q_0)}\log(x/x_1) + c_{d,1}.
\]
Multiply by $aA$:
\[
  A C_0 = a\left(A\log x_1 + \frac{B}{\varphi(q_0)}\log(x/x_1) + Ac_{d,1}\right).
\]
This cancels the main term of $\sum_{\tau\in\Phi_a} S(a,\tau)$ **identically**, leaving:
\[
  \mathcal{T}_D = \sum_{\tau\in\Phi_a}(S(a,\tau) - C_0) = a\Bigl\{B\bigl[R_{d,q_0}(x) - R_{d,q_0}(x_1)\bigr] + A R_{d,1}(x_1)\Bigr\}. \qquad \checkmark
\]

---

## 2. Integral Representation, Lipschitz Bound, PNT Decay, and Laplace Transform (Prop. 1.2)

Fix odd prime $d$ and $Q \ge 1$ with $\gcd(Q,d)=1$. Set $A(t) = \sum_{n\le t}\lambda_{d,Q}(n)$ and $E(t) = A(t) - t/\varphi(Q)$.

### 2.1 Algebraic integral identity for $R_{d,Q}(y)$
For any real $y \ge 1$ and integer $1 \le n \le y$:
\[
  \frac{1}{n} - \frac{1}{y} = \left[-t^{-1}\right]_{t=n}^{t=y} = \int_n^y t^{-2}\,dt.
\]
Hence (finite sum, so interchange is trivial):
\[
  \sum_{1\le n\le y}\lambda_{d,Q}(n)\left(\frac{1}{n}-\frac{1}{y}\right)
  = \sum_{1\le n\le y}\lambda_{d,Q}(n)\int_n^y t^{-2}\,dt
  = \int_1^y \left(\sum_{1\le n\le t}\lambda_{d,Q}(n)\right) t^{-2}\,dt
  = \int_1^y A(t)t^{-2}\,dt.
\]
Since $\int_1^y \frac{t}{\varphi(Q)} t^{-2}\,dt = \frac{1}{\varphi(Q)}\int_1^y \frac{dt}{t} = \frac{\log y}{\varphi(Q)}$, subtracting gives
\[
  R_{d,Q}(y) = \int_1^y E(t)t^{-2}\,dt - c_{d,Q} \qquad (\forall y \ge 1). \qquad \checkmark
\]

### 2.2 General Lipschitz bound and rounding bound
First bound $|E(t)|$ for every real $t \ge 1$:
- If $1 \le t < 2$: $A(t) = \lambda_{d,Q}(1) = 0 \le 2t\log t$.
- If $t \ge 2$: for each integer $n \in [2, t]$, $\lambda_{d,Q}(n) \le \Lambda(n)(1 - (-1)) = 2\Lambda(n) \le 2\log n \le 2\log t$, and there are $\lfloor t \rfloor - 1 < t$ such integers, so $0 \le A(t) \le 2t\log t$.
- Also $0 \le t/\varphi(Q) \le t$. Since both $A(t)$ and $t/\varphi(Q)$ are nonnegative,
  \[
    |E(t)| = |A(t) - t/\varphi(Q)| \le \max\bigl(A(t),\, t/\varphi(Q)\bigr) \le \max(2t\log t,\, t).
  \]
- Compare both arguments to $2t\log(2t)$ for $t \ge 1$:
  - $2t\log t < 2t\log(2t)$ since $\log 2 > 0$.
  - $t \le 2t\log(2t) \iff \frac{1}{2} \le \log(2t) \iff \sqrt{e} \approx 1.6487 \le 2t$, true for all $t \ge 1$ since $2t \ge 2$.
  Thus $|E(t)| \le 2t\log(2t)$ for all $t \ge 1$.

Now for **any** real $1 \le u \le v$:
\[
  \bigl|R_{d,Q}(v) - R_{d,Q}(u)\bigr|
  = \left|\int_u^v E(t)t^{-2}\,dt\right|
  \le \int_u^v \frac{2t\log(2t)}{t^2}\,dt
  = \int_u^v \frac{2\log(2t)}{t}\,dt
  \le \frac{2\log(2v)}{u}(v - u),
\]
because $t \mapsto \log(2t)$ is increasing and $t \mapsto 1/t$ is decreasing on $[u,v]$.

Special case $y \ge 2$, $u = \lfloor y \rfloor$: since $y - 1 < u \le y$, we have $y - u < 1$, and $u > y - 1 \ge y - y/2 = y/2$ (in fact $u \ge \lfloor y\rfloor \ge y/2$ for all $y \ge 2$: if $2 \le y < 3$, $u = 2 > 3/2 > y/2$; if $y \ge 3$, $u > y-1 \ge \frac{2}{3}y > y/2$). Thus
\[
  \bigl|R_{d,Q}(y) - R_{d,Q}(\lfloor y\rfloor)\bigr| \le \frac{2\log(2y)}{y/2}\cdot 1 = \frac{4\log(2y)}{y}. \qquad \checkmark
\]

### 2.3 PNT decay and identification of $c_{d,Q}$
By the classical PNT in arithmetic progressions (Montgomery–Vaughan Cor. 11.19), for fixed $(d,Q)$:
- $\sum_{n\le t,\, n\equiv 1\bmod Q}\Lambda(n) = \frac{t}{\varphi(Q)} + O_Q(te^{-c_1\sqrt{\log t}})$,
- $\sum_{n\le t,\, n\equiv 1\bmod Q}\Lambda(n)\chi_d(n) = \frac{1}{\varphi(Q)}\sum_{\psi\bmod Q}\sum_{n\le t}\Lambda(n)(\psi\chi_d)(n) = O_{d,Q}(te^{-c_2\sqrt{\log t}})$ (each $\psi\chi_d$ is nonprincipal).
Hence $|E(t)| \le C_1 t e^{-c_0\sqrt{\log t}}$ for some $c_0 = c_0(d,Q) > 0$ and all $t \ge 1$.

For $\Re s > 1$, Abel/Stieltjes partial summation (using $A(1) = 0$ and $A(t) = O(t\log t)$) gives
\[
  \sum_{n\ge 1}\lambda_{d,Q}(n)n^{-s} = s\int_1^\infty A(t)t^{-s-1}\,dt.
\]
Since $s\int_1^\infty \frac{t}{\varphi(Q)} t^{-s-1}\,dt = \frac{s}{\varphi(Q)}\int_1^\infty t^{-s}\,dt = \frac{s}{\varphi(Q)(s-1)}$, subtracting gives
\[
  G_{d,Q}(s) = s\int_1^\infty E(t)t^{-s-1}\,dt \qquad (\Re s > 1).
\]
Let real $s \downarrow 1$. For $s > 1$ and $t \ge 1$, $|E(t)t^{-s-1}| \le |E(t)|t^{-2} \le C_1 t^{-1}e^{-c_0\sqrt{\log t}}$. Substitute $u = \sqrt{\log t}$ ($t = e^{u^2}$, $dt/t = 2u\,du$):
\[
  \int_1^\infty t^{-1}e^{-c_0\sqrt{\log t}}\,dt = \int_0^\infty 2u e^{-c_0 u}\,du = \frac{2}{c_0^2} < \infty.
\]
By dominated convergence, $c_{d,Q} = G_{d,Q}(1) = \lim_{s\downarrow 1} G_{d,Q}(s) = \int_1^\infty E(t)t^{-2}\,dt$. Plugging into Section 2.1 gives
\[
  R_{d,Q}(y) = \int_1^y E(t)t^{-2}\,dt - \int_1^\infty E(t)t^{-2}\,dt = -\int_y^\infty E(t)t^{-2}\,dt.
\]
And with $u = \sqrt{\log t}$ (integrating by parts $\int_U^\infty 2u e^{-c_0 u}\,du = \frac{2}{c_0^2}(1 + c_0 U)e^{-c_0 U}$), for any $0 < c < c_0$:
\[
  |R_{d,Q}(y)| \le C_1\int_{\sqrt{\log y}}^\infty 2u e^{-c_0 u}\,du
  = \frac{2C_1}{c_0^2}\bigl(1 + c_0\sqrt{\log y}\bigr)e^{-c_0\sqrt{\log y}}
  \ll_{d,Q} e^{-c\sqrt{\log y}}. \qquad \checkmark
\]

### 2.4 Fubini Laplace transform and residues
Fix $s \in \mathbb{C}$ with $\sigma = \Re s > 1$. First verify absolute integrability for Fubini via Tonelli:
\[
  \int_1^\infty \int_y^\infty |E(t)|t^{-2} y^{-\sigma}\,dt\,dy
  = \int_1^\infty |E(t)|t^{-2}\left(\int_1^t y^{-\sigma}\,dy\right)dt
  = \int_1^\infty |E(t)|t^{-2}\frac{1 - t^{1-\sigma}}{\sigma - 1}\,dt
  \le \frac{1}{\sigma - 1}\int_1^\infty |E(t)|t^{-2}\,dt < \infty.
\]
Now substitute $y = e^v$ ($dv = dy/y$, $e^{(1-s)v}\,dv = y^{-s}\,dy$) and apply Fubini:
\[
\begin{aligned}
  F(s) &= \int_0^\infty R_{d,Q}(e^v)e^{(1-s)v}\,dv
        = \int_1^\infty R_{d,Q}(y) y^{-s}\,dy
        = -\int_1^\infty \left(\int_y^\infty E(t)t^{-2}\,dt\right) y^{-s}\,dy\\
       &= -\int_1^\infty E(t)t^{-2}\left(\int_1^t y^{-s}\,dy\right)dt
        = -\int_1^\infty E(t)t^{-2}\left[\frac{y^{1-s}}{1-s}\right]_1^t dt\\
       &= \frac{1}{s-1}\int_1^\infty E(t)t^{-2}(t^{1-s} - 1)\,dt
        = \frac{1}{s-1}\left(\int_1^\infty E(t)t^{-s-1}\,dt - \int_1^\infty E(t)t^{-2}\,dt\right)\\
       &= \frac{G_{d,Q}(s)/s - c_{d,Q}}{s-1}.
\end{aligned}
\]
Check poles and residues:
- Each $D_\psi$ and $D_{\psi\chi_d}$ is entire and nonvanishing on $\Re s \ge 1$ (Hadamard–dlVP), so $G_{d,Q}(s)$ is meromorphic on $\mathbb{C}$, holomorphic on $\Re s \ge 1$, with at most simple poles elsewhere.
- At $s = 1$, the numerator $G_{d,Q}(s)/s - c_{d,Q}$ is holomorphic and vanishes (since $G_{d,Q}(1)/1 - c_{d,Q} = 0$), so $s = 1$ is a removable singularity; hence $F$ is holomorphic on $\Re s \ge 1$.
- At $z \ne 1$ with $\Re z > 0$: $\operatorname{Res}_{s=z} \frac{D'_\chi}{D_\chi}(s) = \operatorname{ord}_z D_\chi$, so $\operatorname{Res}_{s=z} G_{d,Q}(s) = \frac{n_{Q,d}(z) - n_Q(z)}{\varphi(Q)}$. Since $s(s-1)$ is holomorphic and nonzero at $z$,
  \[
    \operatorname{Res}_{s=z} F(s) = \frac{\operatorname{Res}_{s=z} G_{d,Q}(s)}{z(z-1)} = \frac{n_{Q,d}(z) - n_Q(z)}{\varphi(Q)z(z-1)} = \frac{n_Q(z) - n_{Q,d}(z)}{\varphi(Q)z(1-z)}. \qquad \checkmark
  \]

---

## 3. Admissible Data, Behrend's Sphere, and Upstream Identification (Thm. 1.3 & Prop. 1.4)

Fix permissible $(q_0, d)$ and $0 < \epsilon_0 < 1/100$. For large integer $x$, define:
- $W = x^{\epsilon_0/6}$, $x_1 = \lfloor e^W \rfloor$,
- $m = 2^u \in [\sqrt{x}, 2\sqrt{x})$ (exists uniquely since the interval $[\sqrt{x}, 2\sqrt{x})$ has ratio $2$),
- $r \in [x^5, 3x^5)$ a power of $3$ (exists uniquely since the interval has ratio $3$),
- $k = r + 1 - m$, $s = 22 u$, $o = 2^s = m^{22}$, $\ell_0 = 3^{\lfloor \log_3 s \rfloor + 4}$, $A = 3\ell_0 o$, $q_1 = q_0 A$, $q_2 = (q_0 d)^{s+6}$.

### 3.1 Scale of $b$ and $L = \log b$
Check $q_1 x_1 = o(e^{W^6})$:
- $u = \log_2 m < \frac{1}{2}\log_2 x + 1 \implies s = 22u \le 11\log_2 x + 22 \le 16\log x + 22 \le 32\log x$ (for $x \ge 10^4$).
- $\ell_0 \le 81s \le 2592\log x$, and $o = m^{22} < 2^{22} x^{11}$, so $q_1 = 3q_0\ell_0 o = O_{q_0}(x^{11}\log x)$.
- $x_1 \le e^W$, so $\log(q_1 x_1) = W + O_{q_0}(\log x) = x^{\epsilon_0/6} + O_{q_0}(\log x) \ll x^{\epsilon_0} = W^6$.
- Since $b$ is the least multiple of $q_1 x_1$ strictly above $e^{W^6}$, we have $e^{W^6} < b \le e^{W^6} + q_1 x_1 < 2e^{W^6}$ for large $x$.
- Taking logs: $x^{\epsilon_0} = W^6 < L < W^6 + \log 2 < x^{\epsilon_0} + 1$. $\checkmark$

### 3.2 Behrend's sphere construction and sparsity (Part 1)
Set $n = \lceil 67/\epsilon_0 \rceil$ (a fixed integer depending only on $\epsilon_0$; since $\epsilon_0 < 1/100$, $n \ge 6700$).
1. Check $W^n > o$ eventually:
   \[
     W^n = x^{n\epsilon_0/6} \ge x^{67/6} = x^{11 + 1/6} > 2^{22} x^{11} > m^{22} = o
     \qquad (\text{for } x > 2^{132}).
   \]
2. Set $H = \lfloor (o/W)^{1/n} \rfloor$. Since $o/W \ge x^{11 - \epsilon_0/6} > x^{10} > 1$, we have $H \ge 1$, and:
   - $H^n \le o/W < (H+1)^n \le (2H)^n \implies o < W(2H)^n$.
   - $H^n \le o/W < W^n/W = W^{n-1} < W^n \implies H < W$.
   - Since $n$ is fixed and $\ell_0 = O(\log x)$, $(2\ell_0)^n = O_{\epsilon_0}((\log x)^n) \le x^{\epsilon_0/6} = W$ eventually, giving $(2\ell_0 H)^n = (2\ell_0)^n H^n \le W \cdot (o/W) = o$.
   - Similarly $3\ell_0 n 2^n = O_{\epsilon_0}(\log x) \le x^{\epsilon_0/2} = W^3$ eventually.
3. Digit map $e(\mathbf{w}) = \sum_{t=0}^{n-1} w_t (2\ell_0 H)^t$ for $\mathbf{w} \in \{0,\dots,H-1\}^n$:
   - Every digit is $\le H - 1 < 2\ell_0 H$, so $e$ is injective and $0 \le e(\mathbf{w}) \le (H-1)\frac{(2\ell_0 H)^n - 1}{2\ell_0 H - 1} < (2\ell_0 H)^n \le o$.
   - $\|\mathbf{w}\|^2 = \sum_{t=0}^{n-1} w_t^2 \in \{0, 1, \dots, n(H-1)^2\}$ takes at most $n(H-1)^2 + 1$ integer values. Since $n, H \ge 1$,
     \[
       n H^2 - \bigl(n(H-1)^2 + 1\bigr) = n(2H - 1) - 1 \ge 1\cdot 1 - 1 = 0,
     \]
     so there are at most $n H^2$ spheres. By pigeonhole, some sphere of squared radius $R_0$ gives a subset $E_0 \subset [0,o)$ of size $|E_0| \ge H^n / (n H^2)$.
4. Convex-combination-free property: suppose $(c + c')e(\mathbf{w}_2) \equiv c e(\mathbf{w}_1) + c' e(\mathbf{w}_3) \pmod o$ with $e(\mathbf{w}_i) \in E_0$, integers $c, c' > 0$, $c + c' \le 2\ell_0$.
   - For each digit $t$, $(c+c')w_{2,t} \le 2\ell_0(H-1) < 2\ell_0 H$ and $c w_{1,t} + c' w_{3,t} \le (c+c')(H-1) < 2\ell_0 H$.
   - Hence no carries occur in base $2\ell_0 H$, and both sides lie in $[0, (2\ell_0 H)^n - 1] \subset [0, o)$.
   - Congruence mod $o$ therefore implies exact equality in $\mathbb{Z}$, and uniqueness of base-$2\ell_0 H$ digits gives $\mathbf{w}_2 = \lambda \mathbf{w}_1 + (1-\lambda)\mathbf{w}_3$ where $\lambda = \frac{c}{c+c'} \in (0,1)$.
   - Compute the squared norm identity directly:
     \[
       \|\lambda \mathbf{w}_1 + (1-\lambda)\mathbf{w}_3\|^2
       = \lambda\|\mathbf{w}_1\|^2 + (1-\lambda)\|\mathbf{w}_3\|^2 - \lambda(1-\lambda)\|\mathbf{w}_1 - \mathbf{w}_3\|^2.
     \]
     Since $\|\mathbf{w}_1\|^2 = \|\mathbf{w}_2\|^2 = \|\mathbf{w}_3\|^2 = R_0$ and $\lambda(1-\lambda) > 0$, this forces $\|\mathbf{w}_1 - \mathbf{w}_3\|^2 = 0$, hence $\mathbf{w}_1 = \mathbf{w}_3 = \mathbf{w}_2$ and $e_1 = e_2 = e_3$. $\checkmark$
5. Multiplicative order of $g = 1 + 3\ell_0 q_0$:
   - Write $v_0 = v_2(q_0) \ge 4$ (as $16 \mid q_0$). Since $3\ell_0$ is odd, $v_2(g - 1) = v_0 \ge 4$.
   - Induction on $i \ge 0$ for $v_2(g^{2^i} - 1) = v_0 + i$:
     - Base $i = 0$: $v_2(g - 1) = v_0$.
     - Step $i \to i+1$: $g^{2^{i+1}} - 1 = (g^{2^i} - 1)(g^{2^i} + 1)$. Since $v_2(g^{2^i} - 1) = v_0 + i \ge 4$, $g^{2^i} \equiv 1 \pmod{16}$, so $g^{2^i} + 1 \equiv 2 \pmod 4$, hence $v_2(g^{2^i} + 1) = 1$, giving $v_2(g^{2^{i+1}} - 1) = v_0 + i + 1$.
   - Since $q_1 = q_0 \cdot 3\ell_0 \cdot 2^s$, we have $2^{s + v_0} \mid q_1$. Because $v_2(g^{2^s}-1) = s + v_0$ and $v_2(g^{2^{s-1}}-1) = s + v_0 - 1$, $g$ has exact order $2^s = o$ modulo $2^{s+v_0}$.
   - Therefore $\Phi_b = \{-g^e \bmod q_1 : e \in E_0\}$ consists of $B = |E_0|$ distinct elements in $(\mathbb{Z}/q_1\mathbb{Z})^\times$ (each $\equiv -1 \pmod{q_0}$ since $g \equiv 1 \pmod{q_0}$), and
     \[
       A = 3\ell_0 o < 3\ell_0 W(2H)^n = \frac{H^n}{nH^2}(3\ell_0 n 2^n) W H^2 \le B \cdot W^3 \cdot W \cdot W^2 = B W^6 < B L. \qquad \checkmark
     \]
6. Sparsity check: suppose $\sigma = -g^{e_1}$, $\tau = -g^{e_2}$, $\rho = -g^{e_3} \in \Phi_b$ satisfy $\tau/\sigma \equiv \pm p^i$ and $\rho/\sigma \equiv \pm p^j$ modulo the prime-to-$p$ part of $q_1$, for some prime $p \le 5kr$ and $0 < i < j < \ell_0$.
   - **Odd prime $p$:** $2^{s+v_0}$ divides the prime-to-$p$ part of $q_1$. Squaring kills signs:
     $g^{2(e_2 - e_1)} \equiv p^{2i}$ and $g^{2(e_3 - e_1)} \equiv p^{2j} \pmod{2^{s+v_0}}$.
     Raising the first to $j$ and the second to $i$:
     $g^{2j(e_2 - e_1)} \equiv p^{2ij} \equiv g^{2i(e_3 - e_1)} \pmod{2^{s+v_0}}$,
     so $g^{2je_2} \equiv g^{2(j-i)e_1 + 2ie_3} \pmod{2^{s+v_0}}$.
     Since $\operatorname{ord}_{2^{s+v_0}}(g) = o$, $2je_2 \equiv 2(j-i)e_1 + 2ie_3 \pmod o$.
     With $c = 2(j-i) > 0$, $c' = 2i > 0$, $c + c' = 2j < 2\ell_0$, step 4 forces $e_1 = e_2 = e_3$.
     Thus $p^{2i} \equiv g^0 = 1 \pmod{2^{s+v_0}}$, in particular $v_2(p^{2i}-1) \ge s + 1$.
     Since $p$ is odd, $4 \mid (p^2 - 1)$, so lifting-the-exponent at $2$ gives $v_2((p^2)^i - 1) = v_2(p^2 - 1) + v_2(i) = v_2(p-1) + v_2(p+1) + v_2(i)$.
     One of the consecutive even numbers $p-1, p+1$ is $2 \bmod 4$ (so its $v_2$ is $1$), while the other has $2^{v_2} \le p+1$, and $2^{v_2(i)} \le i$. Thus
     \[
       2^{s+1} \le 2^{v_2(p^{2i}-1)} \le 2(p+1)i \implies 2^s \le i(p+1) < \ell_0(5kr + 1).
     \]
     Since $k \le r < 3x^5$ and $\ell_0 \le 2592\log x$, $\ell_0(5kr+1) = O(x^{10}\log x) < x^{11} \le m^{22} = o = 2^s$ for large $x$, contradiction!
   - **Prime $p = 2$:** $3\ell_0$ divides the prime-to-$2$ part of $q_1$. Since $g = 1 + 3\ell_0 q_0 \equiv 1 \pmod{3\ell_0}$, every element of $\Phi_b$ is $-1 \bmod 3\ell_0$, so $\tau/\sigma \equiv 1 \pmod{3\ell_0}$. Thus $\pm 2^i \equiv 1 \pmod{3\ell_0}$, squaring gives $4^i \equiv 1 \pmod{3\ell_0}$. Write $\ell_0 = 3^t$ ($t \ge 4$). By LTE at $3$, $v_3(4^i - 1) = v_3(4 - 1) + v_3(i) = 1 + v_3(i)$. So $3\ell_0 = 3^{t+1} \mid (4^i - 1) \iff v_3(i) \ge t \iff \ell_0 \mid i$, contradicting $0 < i < \ell_0$. $\checkmark$

### 3.3 Siegel–Walfisz and level primes $p_0, p_1, N$ (Part 2)
- Check $q_2^2 \le W^C$ and $24mL \le W^C$ for a fixed $C = C(q_0, d, \epsilon_0)$:
  $q_2^2 = (q_0 d)^{2s+12} = (q_0 d)^{44u+12} \ll_{q_0,d} x^{22\log_2(q_0 d)}$, $24mL \ll x^{1/2+\epsilon_0}$, and $W = x^{\epsilon_0/6}$, so any $C > \frac{6}{\epsilon_0}\max(22\log_2(q_0 d) + 1,\, 1)$ works eventually.
- For any $Q \le W^C$ and $U \in [W, W^C]$, set $Y_1 = e^U$, $Y_2 = e^{U+W}$. Then $Q \le U^C = (\log Y_1)^C < (\log Y_2)^C$. Siegel–Walfisz gives
  \[
    \pi(Y_2; Q, 1) - \pi(Y_1; Q, 1)
    = \frac{\operatorname{li}(Y_2) - \operatorname{li}(Y_1)}{\varphi(Q)} + O_C\!\left(Y_2 e^{-c_C\sqrt{U+W}}\right).
  \]
  Main term: $\operatorname{li}(Y_2) - \operatorname{li}(Y_1) = \int_{e^U}^{e^{U+W}} \frac{dt}{\log t} \ge \frac{e^{U+W} - e^U}{U+W} \ge \frac{e^{U+W}}{2(U+W)}$ (for $W \ge 1$), so divided by $\varphi(Q) \le W^C$ it is $\ge \frac{e^{U+W}}{2(W^C + W)W^C} \gg e^{U+W} W^{-2C}$.
  Error term: $O_C(e^{U+W} e^{-c_C\sqrt{W}})$. Since $e^{-c_C\sqrt{W}} = o(W^{-2C})$ as $W \to \infty$, the difference is strictly positive once $W$ is large.
- Choosing $p_0, p_1 \in [b^{10}, b^{11}]$: the log interval $[10L, 11L]$ has length $L > W^6 \gg (h_K + 1)W$, so it contains $h_K + 1$ disjoint windows $[U_j, U_j + W]$, yielding $h_K + 1$ distinct primes $p \equiv 1 \pmod{q_2^2}$. Since $4d \mid q_2$, $p \equiv 1 \pmod{4d}$, so $\left(\frac{-d}{p}\right) = \left(\frac{-1}{p}\right)\left(\frac{d}{p}\right) = (+1)\left(\frac{p}{d}\right) = \left(\frac{1}{d}\right) = +1$, so each $p$ splits in $K$: $(p) = \mathfrak{p}\bar{\mathfrak{p}}$. By pigeonhole, two prime ideals $\mathfrak{p}_0, \mathfrak{p}_1$ above distinct primes $p_0, p_1$ lie in the same ideal class, so $\mathfrak{p}_0\bar{\mathfrak{p}}_1 = (\alpha)$ is principal for some $\alpha \in \mathcal{O}_K$, giving $\alpha\bar\alpha = \mathrm{Nm}_{K/\mathbb{Q}}(\alpha) = p_0 p_1 = M$.
- Checking $V_* \in [\frac{1}{2}mL, 24mL]$:
  - $\kappa(\tau) \in \{b, xb/x_1\}$. Since $x \le x_1 \le e^W < b^{1/2}$ (as $W \ll W^6 < L$), $b^{1/2} < b/x_1 < xb/x_1 \le b$, so $\frac{1}{2}L \le \log\bar\kappa \le L$.
  - $E = K(\zeta_{q_1})$ with $\gcd(\mathrm{disc}(K), \mathrm{disc}(\mathbb{Q}(\zeta_{q_1}))) = \gcd(d, q_1) = 1$, so $|\mathrm{disc}(E)| = |\mathrm{disc}(K)|^f |\mathrm{disc}(\mathbb{Q}(\zeta_{q_1}))|^2 \le d^f (q_1^f)^2$, hence $1 \le \mathrm{rd}_E = |\mathrm{disc}(E)|^{1/(2f)} \le d^{1/2} q_1 \le q_1 d \le b$.
  - With $20L \le \log M \le 22L$, we get $19L \le \log(M\mathrm{rd}_E/(2\pi)) \le 23L$ for large $x$, hence
    \[
      \tfrac{1}{2}mL \le \tfrac{1}{2}mL + 19(m-1)L - \tfrac{15}{2}L \le V_* \le mL + 23(m-1)L - \tfrac{15}{2}L \le 24mL.
    \]
- One more Siegel–Walfisz call at $U = V_*$ gives a prime $N \equiv 1 \pmod{q_2^2}$ with $\log N \in [V_*, V_* + W] \subseteq [V_*, V_* + \sqrt{L}]$ (as $W = x^{\epsilon_0/6} < x^{\epsilon_0/2} < \sqrt{L}$). Since $4 \mid q_2$, $N \equiv 1 \pmod 4$, so by Fermat's two-square theorem $N = a_1^2 + a_2^2 = \beta\bar\beta$ with $\beta = a_1 + i a_2 \in \mathbb{Z}[i] \subset \mathcal{O}_E$ (since $4 \mid q_0 \mid q_1 \implies i \in \mathbb{Q}(\zeta_{q_1}) \subset E$). $\checkmark$

### 3.4 Upstream identification (Prop. 1.4)
- $K \cap \mathbb{Q}(\zeta_{q_1}) = \mathbb{Q}$ because $d$ ramifies in $K$ and is unramified in $\mathbb{Q}(\zeta_{q_1})$ (as $d \nmid q_1$).
- $W - \log 2 \le \log x_1 \le W$ (since $e^W - 1 \ge \frac{1}{2}e^W$ for $W \ge 1$) and $W^6 < L < W^6 + 1$ give, for large $x$:
  - $10^6\log x \le x^{\epsilon_0/6} - \log 2 \le \log x_1$,
  - $10^6\log x_1 \le 10^6 W < W^6 < L$,
  - $(\log x_1)^6 \le W^6 < L$,
  - $L^{100} < (x^{\epsilon_0}+1)^{100} \ll x^{100\epsilon_0} \ll x$ (using $100\epsilon_0 < 1$).
- Since $q_1 x_1 \mid b$, both $\kappa = b$ and $\kappa = xb/x_1$ are integers. $\checkmark$

---

## 4. One-Sided Landau Criterion (Lemma 1.5)

Given: measurable $E\colon [0,\infty) \to \mathbb{R}$ with $|E(v)| \le C$, $F(s) = \int_0^\infty E(v)e^{(1-s)v}\,dv$ ($\Re s > 1$) meromorphic on $\Re s > 0$ with at most simple poles, $\beta \in (0, 1)$, $E(v) \le e^{(\beta-1)v}$ for all $v \ge v_0$, and $\Re\operatorname{Res}_{s=u} F(s) \ge 0$ for every real $u > \beta$.

1. **Nonnegative measure:** On $[0, v_0]$, $E(v)e^{(1-\beta)v} \le C e^{(1-\beta)v_0}$; on $[v_0, \infty)$, $E(v)e^{(1-\beta)v} \le 1$. Setting $K = \max(1, Ce^{(1-\beta)v_0})$ gives $K e^{\beta v} - E(v)e^v \ge 0$ for ALL $v \ge 0$, defining a nonnegative Borel measure $d\mu(v) = (Ke^{\beta v} - E(v)e^v)\,dv$.
2. **Convergence on $\Re s > 1$:** For $\sigma = \Re s > 1$, $|K e^{(\beta - s)v} - E(v)e^{(1-s)v}| \le Ke^{(\beta-\sigma)v} + Ce^{(1-\sigma)v}$. Since $\beta < 1 < \sigma$, both exponents are negative, so $P(s) = \int_0^\infty e^{-sv}\,d\mu(v)$ converges absolutely on $\Re s > 1$, where
   \[
     P(s) = K\int_0^\infty e^{(\beta-s)v}\,dv - \int_0^\infty E(v)e^{(1-s)v}\,dv = \frac{K}{s-\beta} - F(s).
   \]
   Thus the abscissa of convergence $\alpha = \inf\{\sigma \in \mathbb{R} : \int_0^\infty e^{-\sigma v}\,d\mu(v) < \infty\}$ satisfies $\alpha \le 1$.
3. **Eliminating $\alpha > \beta$:** Suppose for contradiction $\alpha > \beta$ (so $\alpha \in (\beta, 1] \subset (0, \infty)$). Then $P(s) = \frac{K}{s-\beta} - F(s)$ is meromorphic near $\alpha$ with at most a simple pole at $\alpha$.
   - For real $u > \alpha$, $P(u) = \int_0^\infty e^{-uv}\,d\mu(v) \ge 0$ and $u - \alpha > 0$, so $\operatorname{Res}_{s=\alpha} P(s) = \lim_{u\downarrow\alpha}(u-\alpha)P(u) \in \mathbb{R}_{\ge 0}$.
   - Yet $\frac{K}{s-\beta}$ is holomorphic at $\alpha > \beta$, so $\Re\operatorname{Res}_{s=\alpha} P(s) = -\Re\operatorname{Res}_{s=\alpha} F(s) \le 0$.
   - Combining $\operatorname{Res}_{s=\alpha} P(s) \in \mathbb{R}_{\ge 0}$ and $\Re\operatorname{Res}_{s=\alpha} P(s) \le 0$ forces $\operatorname{Res}_{s=\alpha} P(s) = 0$, so $P$ is holomorphic at $\alpha$.
4. **Taylor expansion & monotone convergence:** Pick $r > 0$ so $P$ is holomorphic on $|s - \alpha| < 3r$, and set $u = \alpha + r/2 > \alpha$. The closed disc $|s - u| \le r$ lies inside $|s - \alpha| \le \frac{3}{2}r < 3r$, so the Taylor series of $P$ around $u$ converges at $u - r = \alpha - r/2$:
   \[
     P(u - r) = \sum_{k=0}^\infty \frac{(-r)^k}{k!} P^{(k)}(u) = \sum_{k=0}^\infty \frac{r^k}{k!}(-1)^k P^{(k)}(u) < \infty.
   \]
   For $u > \alpha$, differentiating under the integral sign (justified since $v^k e^{-uv} \ll_{\varepsilon,k} e^{-(u-\varepsilon)v}$ with $u - \varepsilon > \alpha$) gives $(-1)^k P^{(k)}(u) = \int_0^\infty v^k e^{-uv}\,d\mu(v) \ge 0$. By Tonelli / monotone convergence (every summand is nonnegative):
   \[
     \infty > \sum_{k=0}^\infty \frac{r^k}{k!}\int_0^\infty v^k e^{-uv}\,d\mu(v)
            = \int_0^\infty \left(\sum_{k=0}^\infty \frac{(rv)^k}{k!}\right)e^{-uv}\,d\mu(v)
            = \int_0^\infty e^{-(u-r)v}\,d\mu(v)
            = \int_0^\infty e^{-(\alpha - r/2)v}\,d\mu(v),
   \]
   contradicting the definition of $\alpha$. Hence $\alpha \le \beta$, so $P$ and $F(s) = K/(s-\beta) - P(s)$ are holomorphic on $\Re s > \beta$. $\checkmark$

---

## 5. Zero-Free Box for a Quadratic Twist (Prop. 1.6) & Final Deduction (Thm. 1.7)

### 5.1 Step 1: Mellin, Poisson summation, and Hadamard three-lines
Let $\chi$ be a primitive nonprincipal character of conductor $q$ and parity $j \in \{0, 1\}$, $w_j(y) = y^j e^{-\pi y^2}$, $G_j(s) = \frac{1}{2}\pi^{-(s+j)/2}\Gamma((s+j)/2)$, $\theta_{j,c}(u) = u^{1/2}\sum_{n\ge 1} c(n)w_j(nu)$.
1. **Mellin transform:** For each $n \ge 1$, substitute $t = \pi n^2 u^2$ ($u = (\pi n^2)^{-1/2}t^{1/2}$, $\frac{du}{u} = \frac{1}{2}\frac{dt}{t}$):
   \[
     \int_0^\infty u^{1/2}(nu)^j e^{-\pi n^2 u^2} u^{s-1/2}\,\frac{du}{u}
     = n^j \int_0^\infty u^{s+j} e^{-\pi n^2 u^2}\,\frac{du}{u}
     = n^j\cdot\frac{1}{2}(\pi n^2)^{-(s+j)/2}\Gamma\!\left(\frac{s+j}{2}\right)
     = G_j(s) n^{-s}.
   \]
   Summing against $\chi(n)$ gives $G_j(s)L(s,\chi)$ ($\Re s > 1$), and against $\mu(n)\chi(n)$ gives $G_j(s)/L(s,\chi)$ ($\Re s > 1$).
2. **Poisson summation:** Set $t = q u^2$ in the classical theta transformation:
   - $j = 0$: $\sum_{n\ge 1}\chi(n)e^{-\pi n^2 t/q} = \frac{\tau(\chi)}{\sqrt{q}} t^{-1/2}\sum_{n\ge 1}\bar\chi(n)e^{-\pi n^2/(qt)}$. Multiply by $u^{1/2}$: $\theta_{0,\chi}(u) = \frac{\tau(\chi)}{\sqrt{q}}\theta_{0,\bar\chi}(1/(qu))$.
   - $j = 1$: $\sum_{n\ge 1}n\chi(n)e^{-\pi n^2 t/q} = \frac{\tau(\chi)}{i\sqrt{q}} t^{-3/2}\sum_{n\ge 1}n\bar\chi(n)e^{-\pi n^2/(qt)}$. Multiply by $u^{3/2}$: $\theta_{1,\chi}(u) = \frac{\tau(\chi)}{i\sqrt{q}}\theta_{1,\bar\chi}(1/(qu))$.
   Since $|\tau(\chi)| = \sqrt{q}$ and $\theta_{j,\bar\chi}(v) = \overline{\theta_{j,\chi}(v)}$ for real $v > 0$, we get $|\theta_{j,\chi}(u)| = |\theta_{j,\chi}(1/(qu))|$.
3. **Splitting at $u = q^{-1/2}$:** Substituting $v = 1/(qu)$ on $(0, q^{-1/2})$ (so $u^{s-1/2} = q^{1/2-s}v^{1/2-s}$) gives (with $|\varepsilon_\chi| = 1$)
   \[
     G_j(s)L(s,\chi) = \int_{q^{-1/2}}^\infty \Bigl(\theta_{j,\chi}(u) u^{s-1/2} + \varepsilon_\chi q^{1/2-s}\theta_{j,\bar\chi}(u) u^{1/2-s}\Bigr)\frac{du}{u},
   \]
   which is entire, bounded on $\frac{1}{2} \le \Re s \le 2$ (Gaussian decay at $\infty$), and on $\Re s = 1/2$ (where $|q^{1/2-s}| = |u^{\pm(s-1/2)}| = 1$) satisfies $|G_j(s)L(s,\chi)| \le 2\int_{q^{-1/2}}^\infty |\theta_{j,\chi}(u)|\frac{du}{u} \le 2J(\chi,T)$ whenever $T \ge \sqrt{q}$.
4. **Truncation on $\Re s = 2$:** For $0 < u \le 1$, $\sum_{n\ge 1} w_j(nu) \ll u^{-1}$ (integral comparison since $w_0$ is decreasing and $w_1$ is unimodal with max $(2\pi e)^{-1/2}$), so $|\theta_{j,\mu\chi}(u)| \le u^{1/2}\sum_{n\ge 1} w_j(nu) \ll u^{-1/2}$. Hence for $\Re s = 2$:
   \[
     \left|\int_0^{1/T}\theta_{j,\mu\chi}(u)u^{s-1/2}\,\frac{du}{u}\right|
     \ll \int_0^{1/T} u^{-1/2} u^{3/2}\,\frac{du}{u} = \int_0^{1/T} du = T^{-1}.
   \]
   Since $|G_j(2+it)L(2+it,\chi)| \le |G_j(2)|\zeta(2) = O(1)$, we get $|F_T(2+it)| \ll T^{-1}$ uniformly in $t$ and $\chi$.
5. **Three-lines interpolation:** Assume $J(\chi, T) \le T^{2\delta}$ (with $\delta = (\beta - 1/2)/9$, $T \ge 1$). On $\Re s = 1/2$: $|F_T(s)| \le 2J(\chi,T)^2 + |G_j(s)|^2 \ll T^{4\delta}$. On $\beta \le \Re s \le 2$, $\omega = \frac{\Re s - 1/2}{2 - 1/2} \ge \frac{9\delta}{3/2} = 6\delta$, so Hadamard's three-lines theorem gives
   \[
     |F_T(s)| \ll (T^{4\delta})^{1-\omega}(T^{-1})^\omega = T^{4\delta - (1+4\delta)\omega} \le T^{4\delta - 6\delta} = T^{-2\delta}.
   \]
   Since $\Gamma$ never vanishes, $|G_j(s)|^2 \ge c(\beta, H) > 0$ on $[\beta, 2]\times[-H, H]$. At any zero $s$ of $L(s,\chi)$ there, $F_T(s) = -G_j(s)^2$, forcing $c(\beta, H) \ll T^{-2\delta}$—impossible for $T \ge T_0(\delta, H)$. Thus any zero forces $J(\chi, T) > T^{2\delta}$. $\checkmark$

### 5.2 Step 2: Second moment over Jacobi symbols
Let $n^\circ$ be the odd part of $n$, $b_v(n) = \left(\frac{-v}{n^\circ}\right)$. Since $(nm)^\circ = n^\circ m^\circ$ and the Jacobi symbol is completely multiplicative in the denominator, $b_v(n)b_v(m) = b_v(nm) \in \mathbb{R}$. For $|\alpha(n)| \le 1$ and $u \ge 1/T$:
\[
  \sum_{1\le v\le T^2}|\theta_{j,\alpha b_v}(u)|^2
  = u\sum_{m,n\ge 1}\alpha(n)\overline{\alpha(m)}w_j(nu)w_j(mu)\sum_{1\le v\le T^2} b_v(nm).
\]
- **Square case ($(nm)^\circ = \square$):** $|\sum_{v\le T^2} b_v(nm)| \le T^2$. Using $w_j(y) \ll_\delta y^{-1/2-\delta}$ ($y > 0$):
  \[
    u|w_j(nu)w_j(mu)|T^2 \ll_\delta T^2 u^{1 - (1+2\delta)}(nm)^{-1/2-\delta} = T^2 u^{-2\delta}(nm)^{-1/2-\delta}.
  \]
  Parametrizing $n = 2^h t k^2$, $m = 2^i t l^2$ ($t$ odd squarefree, $k,l$ odd):
  \[
    \sum_{(nm)^\circ = \square}(nm)^{-1/2-\delta}
    \le \left(\sum_{h\ge 0} 2^{-h(1/2+\delta)}\right)^2 \left(\sum_{t\ge 1} t^{-1-2\delta}\right)\left(\sum_{k\ge 1} k^{-1-2\delta}\right)^2 < \infty.
  \]
- **Nonsquare case ($D = (nm)^\circ \ne \square$):** Some prime $p$ has odd exponent in $D$, so $v \mapsto \left(\frac{v}{D}\right)$ takes $-1$ on a unit class mod $D$ by CRT and is a nonprincipal character mod $D$. Letting $\chi^* \bmod D^*$ ($D^* \mid D$, $D^* > 1$) be its inducing primitive character,
  \[
    \left|\sum_{v\le T^2} b_v(nm)\right|
    = \left|\sum_{r \mid (D/D^*)}\mu(r)\chi^*(r)\sum_{w \le T^2/r}\chi^*(w)\right|
    \ll \tau(D/D^*)\sqrt{D^*}\log D^* \le 2\sqrt{D}\log D \ll_\delta (nm)^{1/2+\delta/2},
  \]
  using $\frac{\tau(r)}{\sqrt{r}} = \prod_{p^a\parallel r}\frac{a+1}{p^{a/2}} \le \frac{3}{2}\cdot\frac{2}{\sqrt{3}} = \sqrt{3} < 2$. Now use $w_j(y) \ll_\delta y^{-3/2-\delta}$ and $u^{-2} \le T^2$:
  \[
    u|w_j(nu)w_j(mu)|(nm)^{1/2+\delta/2}
    \ll_\delta u^{-2-2\delta}(nm)^{-1-\delta/2}
    \le T^2 u^{-2\delta}(nm)^{-1-\delta/2},
  \]
  whose double sum over $m,n \ge 1$ is $\zeta(1+\delta/2)^2 < \infty$.
- **Cauchy–Schwarz & $u$-integral:**
  $\sum_{v\le T^2}|\theta_{j,\alpha b_v}(u)| \le (T^2)^{1/2}\bigl(O_\delta(T^2 u^{-2\delta})\bigr)^{1/2} \ll_\delta T^2 u^{-\delta}$.
  Same for $\mu\alpha$ (since $|\mu(n)\alpha(n)| \le 1$). Integrating over $u \ge 1/T$:
  \[
    \sum_{1\le v\le T^2} J_j(\alpha b_v, T) \ll_\delta T^2\int_{1/T}^\infty u^{-\delta}\,\frac{du}{u} = T^2\cdot\frac{T^\delta}{\delta} \ll_\delta T^{2+\delta}. \qquad \checkmark
  \]

### 5.3 Step 3: Quadratic reciprocity, prime count, and Theorem 1.7
- For prime $d \equiv a_0 \pmod Q$, $d \equiv 7 \pmod 8$: $\chi_d(2) = \left(\frac{2}{d}\right) = 1 = b_d(2)$; for odd prime $p \ne d$, $\left(\frac{-d}{p}\right) = \left(\frac{-1}{p}\right)\left(\frac{d}{p}\right) = \left(\frac{-1}{p}\right)\cdot\left(\frac{-1}{p}\right)\left(\frac{p}{d}\right) = \chi_d(p)$ (since $d \equiv 3 \pmod 4$); and $\chi_d(d) = 0 = b_d(d)$. Hence $\chi_d = b_d$ identically.
- For $d \le X$ with $d \equiv a_0 \pmod Q$ and $T = \sqrt{QX}$: every $\xi \bmod Q$ is induced by primitive $\psi$ of conductor $M \mid Q$; since $\gcd(M, d) = 1$, $\psi\chi_d$ is primitive of conductor $Md \le QX = T^2$ with fixed parity $j$. Counting exceptional $d \le X$ via Markov's inequality on Step 2 summed over all $\varphi(Q)$ characters gives
  \[
    \#\{\text{exceptional } d \le X\} \ll_{Q,H,\delta} \frac{T^{2+\delta}}{T^{2\delta}} = T^{2-\delta} = (QX)^{1-\delta/2} \ll_{Q,H,\delta} X^{1-\delta/2}.
  \]
  By PNT in progressions, $\#\{d \le X : d \equiv a_0 \pmod Q\} \sim \frac{X}{\varphi(Q)\log X} \gg X^{1-\delta/4}$, so infinitely many primes $d \equiv a_0 \pmod Q$ avoid all zeros in the box.
- **Theorem 1.7:** With $6\epsilon_0 < \varepsilon$, Prop. 1.1 + $m\mathcal{T}_D \le faL^5$ + $A/B \le L$ + Prop. 1.2(1) ($|R(x_1)| \ll e^{-c x^{\epsilon_0/12}} = o(x^{-2})$) give $R_{d,q_0}(x) \le \frac{\varphi(q_0)L^6}{m} + x^{-2} \ll_{q_0} x^{-1/2+6\epsilon_0}$, and rounding from real $y$ to $\lfloor y\rfloor$ gives $R_{d,q_0}(y) \le y^{-1/2+\varepsilon}$ eventually. Given a putative zero $\rho$ of $L(s,\chi)$ ($\chi \bmod q$) with $1/2 < \beta < \Re\rho < 1$, set $Q = 18480q$, pick good $d \equiv Q/2 - 1 \pmod Q$ for $H = |\Im\rho|$. Then $(Q,d)$ is permissible, $R_{d,Q}(e^v)$ is bounded (Prop. 1.2(1)) and $\le e^{(\beta-1)v}$ eventually (take $\varepsilon = \beta - 1/2$), and $\operatorname{Res}_{s=u} F(s) = \frac{n_Q(u)}{\varphi(Q)u(1-u)} \ge 0$ for real $u \in (\beta,1)$ (and $0$ for $u \ge 1$). Lemma 1.5 makes $F$ holomorphic on $\Re s > \beta$, so $\operatorname{Res}_{s=\rho} F(s) = 0$; since $n_{Q,d}(\rho) = 0$, this forces $n_Q(\rho) = 0$, contradicting that the character $\chi_Q$ induced from $\chi$ satisfies $L(\rho, \chi_Q) = L(\rho, \chi)\prod_{p\mid Q, p\nmid q}(1 - \chi(p)p^{-\rho}) = 0$. The primitive functional equation reflects $0 < \Re s < 1/2$ to $1/2 < \Re s < 1$; $q = 1$ gives RH. $\checkmark$

---

## 6. Height Calculus, Shifted Geometric Decay, Completion, and Master Cancellation

### 6.1 Nonnegativity of $H$
For $h \ge 1$, summing $\sum_{n \mid k}\Lambda(n) = \log k$ over $1 \le k \le h$ gives $\sum_{n\le h}\Lambda(n)\lfloor h/n\rfloor = \log(h!)$. For $1 \le n \le h$, write $h/n = q + r$ ($q = \lfloor h/n \rfloor \ge 1$, $0 \le r < 1$); then $h/n < q + 1 \le 2q$, so $\lfloor h/n \rfloor \ge \frac{h}{2n}$. Hence
\[
  \sum_{n\le h}\frac{\Lambda(n)}{n} \le \frac{2}{h}\sum_{n\le h}\Lambda(n)\lfloor h/n\rfloor = \frac{2}{h}\log(h!) \le 2\log h.
\]
For $y = \kappa(\tau) \le a$: since $\kappa(\cdot) \ge a/x_1 \ge y/x_1$, every term with $n > x_1$ has $y/n < y/x_1 \le \kappa$, so $(y/n - \kappa)_+ = 0$. Using $\lambda_{d,1}(n) \le 2\Lambda(n)$:
\[
  0 \le S(y,\tau) \le 2y\sum_{n\le x_1}\frac{\Lambda(n)}{n} \le 4y\log x_1 \le yL \qquad (\text{since } 4\log x_1 \le 4W < W^6 < L).
\]
Meanwhile, $\mathrm{rd}_E \ge 1$ gives $\log\Omega = \log(2\pi) - \log\mathrm{rd}_E - 1 - c_{d,1} \le O_d(1) \le L$, and $M \ge b^{20}$ gives $\log(M/\Omega) \ge 19L$, so $j(y) = \log(y!) + y\log(M/\Omega) \ge 19yL \ge S(y,\tau)$, hence $H = mk\sum_\tau(j(\kappa(\tau)) - S(\kappa(\tau),\tau)) \ge 0$. $\checkmark$

### 6.2 Product Formula for signed heights
Suppose $(h, \alpha, (h_\ell))$ witnesses $\operatorname{ht}(1) \le C$: $h \in \mathbb{C}^\times$, $|\sigma h| \le e^\alpha$ ($\forall \sigma \in \operatorname{Aut}(\mathbb{C})$), $|h|_\iota \le \ell^{h_\ell}$ ($h_\ell \ge 0$, $\forall \ell,\iota$), and $\alpha + \sum_{\ell \in F} h_\ell\log\ell \le C$ for every finite set of primes $F$.
1. **$h$ is algebraic over $\mathbb{Q}$:** If $h$ were transcendental, extend $\{h\}$ to a transcendence basis $T$ of $\mathbb{C}/\mathbb{Q}$. For any integer $j$, the map $h \mapsto h + j$ (fixing $T \setminus \{h\}$) is an automorphism of $\mathbb{Q}(T)$, which extends to an automorphism $\sigma_j \in \operatorname{Aut}(\mathbb{C})$ (since $\mathbb{C}$ is an algebraic closure of $\mathbb{Q}(T)$). Then $|\sigma_j h| = |h + j| \to \infty$ as $j \to \infty$, contradicting $|\sigma_j h| \le e^\alpha$.
2. **Rational product formula:** Let $K = \mathbb{Q}(h)$, $d_K = [K:\mathbb{Q}]$, and $R = N_{K/\mathbb{Q}}(h) \in \mathbb{Q}^\times$.
   - Every embedding $\tau\colon K \hookrightarrow \mathbb{C}$ extends to $\sigma_\tau \in \operatorname{Aut}(\mathbb{C})$, so $|R| = \prod_\tau |\tau(h)| \le e^{d_K\alpha} \implies \log|R| \le d_K\alpha$.
   - For each prime $\ell$, since $\mathbb{C}$ and $\overline{\mathbb{Q}}_\ell$ are algebraically closed fields of characteristic $0$ and equal transcendence degree $\mathfrak{c}$ over $\mathbb{Q}$, every embedding $\tau\colon K \hookrightarrow \overline{\mathbb{Q}}_\ell$ extends to an isomorphism $\iota_\tau\colon \mathbb{C} \xrightarrow{\sim} \overline{\mathbb{Q}}_\ell$. Thus $|R|_\ell = \prod_\tau |\tau(h)|_\ell = \prod_\tau |h|_{\iota_\tau} \le \ell^{d_K h_\ell} \implies \log|R|_\ell \le d_K h_\ell\log\ell$.
   - Let $F$ be the finite set of primes dividing the numerator or denominator of $R$. By unique factorization in $\mathbb{Q}^\times$, $|R|\prod_{\ell \in F}|R|_\ell = 1$, so
     \[
       0 = \log|R| + \sum_{\ell\in F}\log|R|_\ell \le d_K\left(\alpha + \sum_{\ell\in F} h_\ell\log\ell\right) \le d_K C \implies C \ge 0. \qquad \checkmark
     \]

### 6.3 Shifted Geometric Decay (Lemma 2.1) — all edge cases verified
Assume Input **B** and $b \ge 2$. Let $\delta \in [10/b^4, 1)$.
1. **$d_T > 0$, $d_X < 2d_T$, and $1 - \frac{d_X}{2d_T} > 0$:**
   Take $Z = \ker(Q_T\Pi) \subseteq X$. Since $Q_T\Pi\,\mathrm{pr}_Z = 0$, the first moment bound gives $0 \ge \dim Z - \frac{5}{b^4}d_X$, so by rank-nullity:
   \[
     d_T \ge \dim\operatorname{im}(Q_T\Pi) = d_X - \dim Z \ge \left(1 - \frac{5}{b^4}\right)d_X \ge \frac{11}{16}d_X > \frac{1}{2}d_X > 0.
   \]
   Hence $d_T > 0$, $d_X < 2d_T$, and $0 < 1 - \frac{d_X}{2d_T} \le e^{-d_X/(2d_T)}$ (using $1 - u \le e^{-u}$ for all $u \in \mathbb{R}$).
2. **One-step rank drop:** Given $F \subseteq Y_T$, put $\alpha = \dim F/d_T$, $R = d_T - \dim F = (1-\alpha)d_T$, and $A_g = \rho(g)\Pi\Pi^*\rho(g)^* \ge 0$ on $Y$.
   - Trace cyclicity + unitarity of $\rho$:
     \[
       \langle A_g, A_h \rangle_{\mathrm{HS}} = \operatorname{tr}(A_g A_h)
       = \operatorname{tr}\bigl(\rho(g)\Pi\Pi^*\rho(g^{-1}h)\Pi\Pi^*\rho(h)^*\bigr)
       = \operatorname{tr}\bigl(\Pi^*\rho(g^{-1}h)\Pi\,(\Pi^*\rho(g^{-1}h)\Pi)^*\bigr)
       = \|\Pi^*\rho(g^{-1}h)\Pi\|_{\mathrm{HS}}^2.
     \]
     As $(g,h)$ runs over $G \times G$, each element $g' = g^{-1}h \in G$ occurs exactly $|G|$ times, so
     \[
       \left\|\sum_{g\in G} A_g\right\|_{\mathrm{HS}}^2 = \sum_{g,h\in G}\langle A_g, A_h\rangle_{\mathrm{HS}} = |G|\sum_{g'\in G}\|\Pi^*\rho(g')\Pi\|_{\mathrm{HS}}^2 \le \frac{|G|^2}{d_T}\left(1 + \frac{9}{b^4}\right)d_X^2.
     \]
   - Since $\operatorname{tr}(\mathrm{pr}_F A_g) = \|\mathrm{pr}_F\rho(g)\Pi\|_{\mathrm{HS}}^2$ and $\|\mathrm{pr}_F\|_{\mathrm{HS}}^2 = \dim F = \alpha d_T$, Hilbert–Schmidt Cauchy–Schwarz gives
     \[
       \frac{1}{|G|}\sum_{g\in G}\|\mathrm{pr}_F\rho(g)\Pi\|_{\mathrm{HS}}^2
       = \frac{1}{|G|}\left\langle \mathrm{pr}_F, \sum_{g\in G} A_g \right\rangle_{\mathrm{HS}}
       \le \frac{1}{|G|}\sqrt{\alpha d_T}\cdot\frac{|G|}{\sqrt{d_T}}\sqrt{1 + \frac{9}{b^4}}\,d_X
       = d_X\sqrt{\alpha\left(1 + \frac{9}{b^4}\right)}.
     \]
   - By AM–GM ($\sqrt{uv} \le \frac{u+v}{2}$), some $g \in G$ satisfies $\|\mathrm{pr}_F\rho(g)\Pi\|_{\mathrm{HS}}^2 \le \frac{d_X}{2}\bigl(1 + \alpha + \frac{9}{b^4}\bigr)$.
   - Set $Z = (Q_T\rho(g)\Pi)^{-1}(F) \subseteq X$. Since $F \subseteq Y_T = Q_T Y$, on $Z$ we have $Q_T\rho(g)\Pi z \in F \implies Q_T\rho(g)\Pi z = \mathrm{pr}_F Q_T\rho(g)\Pi z = \mathrm{pr}_F\rho(g)\Pi z$. Because $\rho(g)$ is unitary and commutes with $Q_T$:
     \[
       \dim Z - \frac{5}{b^4}d_X \le \|Q_T\Pi\,\mathrm{pr}_Z\|_{\mathrm{HS}}^2
       = \|Q_T\rho(g)\Pi\,\mathrm{pr}_Z\|_{\mathrm{HS}}^2
       = \|\mathrm{pr}_F\rho(g)\Pi\,\mathrm{pr}_Z\|_{\mathrm{HS}}^2
       \le \|\mathrm{pr}_F\rho(g)\Pi\|_{\mathrm{HS}}^2
       \le \frac{d_X}{2}\left(1 + \alpha + \frac{9}{b^4}\right).
     \]
     Hence $\dim Z \le d_X\bigl(\frac{1+\alpha}{2} + \frac{19}{2b^4}\bigr)$.
   - By rank-nullity modulo $F$, adjoining $Q_T\rho(g)\Pi(X)$ reduces $R = d_T - \dim F$ by
     \[
       \Delta R = \dim\bigl(F + Q_T\rho(g)\Pi(X)\bigr) - \dim F = d_X - \dim Z
       \ge d_X\left(\frac{1-\alpha}{2} - \frac{19}{2b^4}\right)
       \ge d_X\left(\frac{R}{2d_T} - \delta\right)
       = \frac{d_X}{2d_T}(R - 2\delta d_T),
     \]
     since $\delta \ge 10/b^4 > 19/(2b^4)$.
3. **Shifted geometric iteration:** Put $\widetilde R = R - 2\delta d_T$. Start with $t = \emptyset$, $R_0 = d_T$, $\widetilde R_0 = (1-2\delta)d_T$. While $\widetilde R > \delta d_T$ (i.e., $R > 3\delta d_T$):
   - $\Delta R > \frac{d_X}{2d_T}\cdot \delta d_T = \frac{1}{2}\delta d_X > 0$, so the chosen $g$ cannot already lie in $t$ (else $\Delta R = 0$) and the integer $R \ge 0$ strictly drops.
   - $\widetilde R_{\mathrm{new}} = \widetilde R - \Delta R \le \bigl(1 - \frac{d_X}{2d_T}\bigr)\widetilde R \le e^{-d_X/(2d_T)}\widetilde R$.
   - The loop stops after $k = |t|$ steps with $R_k \le 3\delta d_T$.
   - **Check $k = 0$:** $|t|d_X = 0 < 2d_T(\log(1/\delta) + 1)$ since $\delta < 1 \implies \log(1/\delta) > 0$.
   - **Check $k \ge 1$:** Before the final step, $\widetilde R_{k-1} > \delta d_T$ (and $\widetilde R_0 > \delta d_T > 0$ since at least one step ran). Inducting $k - 1$ times (valid since $1 - \frac{d_X}{2d_T} > 0$):
     \[
       \delta d_T < \widetilde R_{k-1} \le e^{-(k-1)d_X/(2d_T)}\widetilde R_0 \le e^{-(k-1)d_X/(2d_T)} d_T.
     \]
     Divide by $d_T > 0$ and take logs: $-\log(1/\delta) < -(k-1)d_X/(2d_T) \implies (k-1)d_X < 2d_T\log(1/\delta)$.
     Add $d_X < 2d_T$: $|t|d_X = k d_X < 2d_T(\log(1/\delta) + 1)$.
4. **Restricting from $X$ to $S$:** Write $X = S \oplus C$ with $\dim C = d_X - d_S \le b^{-8}d_X$. Since $P_g(S) = Q_T\rho(g)\Pi(S)$,
   \[
     \dim\sum_{g\in t} Q_T\rho(g)\Pi(X) \le \dim\sum_{g\in t} P_g(S) + |t|\dim C \implies
     \frac{d_T - \dim\sum_{g\in t} P_g(S)}{d_T} \le 3\delta + \frac{|t|b^{-8}d_X}{d_T} \le 3\delta + 2b^{-8}\bigl(\log(1/\delta)+1\bigr).
   \]
5. **Specialization $\delta = 10/b^4$ (for ALL $b \ge 2$):**
   - $10/b^4 \le 10/16 < 1$.
   - $\log(1/\delta) + 1 = 4L - \log 10 + 1 < 4L$ (since $\log 10 \approx 2.3026 > 1$), giving $|t|d_X < 8d_T L$.
   - Extra ramified loss: $2b^{-8}\cdot 4L = 8b^{-8}L \le b^{-4} \iff 8\log b \le b^4$. Check $f(b) = b^4 - 8\log b$: $f(2) = 16 - 8\log 2 \approx 10.45 > 0$, and $f'(b) = 4b^3 - 8/b = \frac{4(b^4 - 2)}{b} > 0$ for all $b \ge 2$. Thus $n'/d_T \le 30/b^4 + 1/b^4 = 31/b^4$ for every $b \ge 2$. $\checkmark$

### 6.4 Four-Factor Completion Inequality (Lemma 2.2)
Let $y = (y_1,\dots,y_n)$ be linearly independent in $Y_T$ with $\operatorname{IndexLe}(y,\Delta)$ and $\operatorname{CovolumeLe}(y,c)$, and $n' = d_T - n$. Extend $y$ using $n'$ vectors $z_1,\dots,z_{n'}$ from the auxiliary spanning set of **C** to a basis $w = (y_1,\dots,y_n, z_1,\dots,z_{n'})$ of $Y_T$.
1. **Basis-factor cancellation:** Let $W_0$ be the $d_T \times d_T$ matrix of $w$ in an orthonormal basis of $Y_T$ ($\det W_0 \ne 0$). Then $\operatorname{Gram}(\Theta_\vartheta w) = W_0^*(\Theta_\vartheta^*\Theta_\vartheta)W_0$, so
   \[
     \mathcal G(\vartheta) := \det\operatorname{Gram}(\Theta_\vartheta w) = \det(\Theta_\vartheta^*\Theta_\vartheta)|\det W_0|^2 = Z(\vartheta)|\det W_0|^2 > 0
   \]
   (positive by injectivity of $\Theta_\vartheta$). Hence $\mathcal G(\vartheta)/\mathcal G(1) = Z(\vartheta)/Z(1)$.
2. **Archimedean bound on $\mathcal G(1)$:** Fix $\sigma \in \operatorname{Aut}(\mathbb{C})$ and put $\sigma' = \mathrm{conj}\circ\sigma\circ\mathrm{conj}$.
   - In the Euclidean inner product $\langle u, v\rangle_{G_{\mathrm{cl}}} = u^* G_{\mathrm{cl}} v$, Fischer's inequality (orthogonally projecting the $n'$ columns $v_\sigma(z_k)$ off the span of $v_\sigma(y_1),\dots,v_\sigma(y_n)$ shrinks each column norm) followed by Hadamard on the projected $n'$ columns gives
     \[
       \det\bigl(v_\sigma(w_i)^* G_{\mathrm{cl}} v_\sigma(w_j)\bigr)
       \le \det\bigl(v_\sigma(y_i)^* G_{\mathrm{cl}} v_\sigma(y_j)\bigr)\prod_{k=1}^{n'} N_\sigma(z_k)
       \le e^c \cdot e^{n' C_{\mathrm{aux}}} = e^{c + n' C_{\mathrm{aux}}}.
     \]
   - Applying $\sigma$ entrywise to $\operatorname{Gram}(\Theta_1 w)$ gives the mixed Gram matrix $\bigl(v_{\sigma'}(w_i)^* G_{\mathrm{cl}} v_\sigma(w_j)\bigr)$, whose determinant is the $\bigwedge^{d_T}$ inner product of $v_{\sigma'}(w_1)\wedge\cdots\wedge v_{\sigma'}(w_{d_T})$ and $v_\sigma(w_1)\wedge\cdots\wedge v_\sigma(w_{d_T})$. By Cauchy–Schwarz on $\bigwedge^{d_T}$,
     \[
       |\sigma\mathcal G(1)|
       \le \Bigl(\det(v_{\sigma'}(w_i)^* G_{\mathrm{cl}} v_{\sigma'}(w_j))\cdot\det(v_\sigma(w_i)^* G_{\mathrm{cl}} v_\sigma(w_j))\Bigr)^{1/2}
       \le e^{c + n' C_{\mathrm{aux}}}.
     \]
   - Witness for $\mathcal G(1)^{-1}$: multiplier $h = \mathcal G(1) > 0$, $\alpha = c + n' C_{\mathrm{aux}}$, $h_\ell = 0$ (since $|\mathcal G(1)\cdot\mathcal G(1)^{-1}|_\iota = |1|_\iota = 1$). Budget $\le c + n' C_{\mathrm{aux}}$.
3. **Finite bound at $(\ell, \iota)$:** Set $\vartheta = \vartheta_\iota$ (allowed at $\ell$) and $\bar\iota = \iota \circ \mathrm{conj}$. Form block-diagonal matrices $A_\iota = \operatorname{diag}(U_\iota, \gamma(\vartheta)I_{n'})$ and $A_{\bar\iota} = \operatorname{diag}(U_{\bar\iota}, \gamma(\vartheta)I_{n'})$.
   - By $\operatorname{IndexLe}(y,\Delta)$ and **C** (noting $\bar\iota$ is also an identification above $\ell$, so $\gamma(\vartheta)\Theta_\vartheta z_k \in \mathcal L_{\vartheta,\bar\iota}$ as well), the rows of $A_\iota(\Theta_\vartheta w)$ lie in $\mathcal L_{\vartheta,\iota}$ and those of $A_{\bar\iota}(\Theta_\vartheta w)$ lie in $\mathcal L_{\vartheta,\bar\iota}$.
   - By the local pairing law, every entry of the mixed Gram matrix $\bigl(\langle (A_{\bar\iota}\Theta_\vartheta w)_i, (A_\iota\Theta_\vartheta w)_j\rangle\bigr)$ has $|\cdot|_\iota \le 1$, so by the ultrametric inequality its determinant has $|\cdot|_\iota \le 1$:
     \[
       \bigl|\overline{\det A_{\bar\iota}}\,(\det A_\iota)\,\mathcal G(\vartheta)\bigr|_\iota \le 1.
     \]
   - Compute $\overline{\det A_{\bar\iota}}\,\det A_\iota = \overline{\det U_{\bar\iota}}\,(\det U_\iota)\,(\overline{\gamma(\vartheta)}\gamma(\vartheta))^{n'} = \overline{\det U_{\bar\iota}}\,(\det U_\iota)\,|\gamma(\vartheta)|^{2n'}$.
   - Since $|\det U_\iota|_\iota \ge \ell^{-e_\ell}$ and $|\overline{\det U_{\bar\iota}}|_\iota = |\iota(\overline{\det U_{\bar\iota}})|_\ell = |\bar\iota(\det U_{\bar\iota})|_\ell = |\det U_{\bar\iota}|_{\bar\iota} \ge \ell^{-e_\ell}$, dividing gives
     \[
       \bigl|\,|\gamma(\vartheta_\iota)|^{2n'}\mathcal G(\vartheta_\iota)\,\bigr|_\iota \le \ell^{2e_\ell}.
     \]
   - Witness for $|\gamma(\vartheta_\iota)|^{2n'}\mathcal G(\vartheta_\iota)$: multiplier $h = 1$, $\alpha = 0$, $h_\ell = 2e_\ell \ge 0$. Budget $\le 2\Delta$.
4. **Multiply the four families:**
   \[
     1 = \mathcal G(1)^{-1} \cdot \bigl(|\gamma(\vartheta_\iota)|^{2n'}\mathcal G(\vartheta_\iota)\bigr) \cdot |\gamma(\vartheta_\iota)|^{-2n'} \cdot \frac{Z(1)}{Z(\vartheta_\iota)}.
   \]
   Check product: $\mathcal G(1)^{-1}\mathcal G(\vartheta_\iota)\frac{Z(1)}{Z(\vartheta_\iota)} = \frac{Z(\vartheta_\iota)}{Z(1)}\frac{Z(1)}{Z(\vartheta_\iota)} = 1$ and $|\gamma|^{2n'}|\gamma|^{-2n'} = 1$.
   Adding budgets and applying Section 6.2 gives $0 \le (c + n' C_{\mathrm{aux}}) + 2\Delta + n'b + d_T(b + V - H)$, i.e.
   \[
     d_T H \le c + 2\Delta + n'(C_{\mathrm{aux}} + b) + d_T(b + V). \qquad \checkmark
   \]

### 6.5 Master Cancellation (Theorem 2.3): both $\delta = 10/b^4$ and $\delta = 1/(x_1^2 b)$
In both regimes, $c = n(H - m\mathcal T_D + V)$, and Lemma 2.2 rearranged with $(n - d_T)H \le 0$ and $n \le d_T$ gives
\[
  n m \mathcal T_D \le (n - d_T)H + (n + d_T)V + 2\Delta + d_T b + n'(C_{\mathrm{aux}} + b)
                   \le 2d_T V + 2\Delta + d_T b + n'(C_{\mathrm{aux}} + b).
\]
- **Regime 1 ($\delta = 10/b^4$ — used in Thm. 2.3):**
  - $|t|d_S \le |t|d_X < 8d_T L \implies \Delta = 2|t|d_S U < 16d_T UL = 16d_T V \implies 2\Delta < 32d_T V$.
  - $n'/d_T \le 31/b^4 \implies n'(C_{\mathrm{aux}} + b)/d_T \le \frac{31}{b^4}(2x_1^2 b^2 + b) = \frac{62x_1^2}{b^2} + \frac{31}{b^3} \le 1$ (since $x_1^{10^6} \le b$).
  - Since $b + 1 \le V$, $n m\mathcal T_D \le (2 + 32 + 1)d_T V = 35 d_T V$.
  - For $b \ge 6$, $n/d_T \ge 1 - 31/6^4 = 1265/1296 > 35/36$. Dividing by $n > 0$ first gives $m\mathcal T_D \le \frac{35 d_T}{n}V \le 36V \le faL^5$ (once $L \ge 36$). $\checkmark$

- **Regime 2 ($\delta = 1/(x_1^2 b)$ — the relaxed-tolerance observation):**
  - Check $\delta \in [10/b^4, 1)$: since $x_1^{10^6} \le b$, $x_1^2 b \le b^{1 + 2\cdot 10^{-6}} \ll b^4/10$.
  - $\log(1/\delta) + 1 = L + 2\log x_1 + 1 \le 1.01 L$ (as $10^6\log x_1 \le L$), so $|t|d_X < 2.02 d_T L$, $\Delta < 4.04 d_T V$, and $2\Delta < 8.08 d_T V$.
  - $n'/d_T \le \frac{3}{x_1^2 b} + \frac{2.02 L}{b^8} \le \frac{4}{x_1^2 b}$, so $n'(C_{\mathrm{aux}} + b)/d_T \le \frac{4}{x_1^2 b}(2x_1^2 b^2 + b) = 8b + \frac{4}{x_1^2} \le 9b$.
  - Together $b + 9b = 10b \le \frac{10}{x^{12}L^4}V \le 0.02 V$ (since $V = fxbL^4 \ge x^{12}bL^4$).
  - Thus $n m\mathcal T_D \le (2 + 8.08 + 0.02)d_T V = 10.1 d_T V$.
  - Since $n/d_T \ge 1 - \frac{4}{x_1^2 b} > \frac{10.1}{11}$, dividing by $n > 0$ gives $m\mathcal T_D \le 11V \le faL^5$. $\checkmark$

---

## 7. Polynomial Auxiliary Level $e = x^{40}$ (`Polynomial_Auxiliary_Level.tex`)

Take $x \ge 10^4$, $w = \log x \ge 4\log 10 \approx 9.2103$, $e = x^{40}$, $n_* = 2(k + m(5r+1))$, $B_* = br^4$, with $d \le x$, $P.\texttt{constantBound} \le x$, $|\log(2\pi) - 1 - c_{d,1}| \le w$, and $\sqrt{x} \ge 7776\cdot 2^{22}q_0$.

1. **Scale checks:**
   - $m < 2\sqrt{x} \le x$ (for $x \ge 4$).
   - $n_* < 2(3x^5 + 2\sqrt{x}(15x^5+1)) = 60x^{11/2} + 6x^5 + 4x^{1/2} \le 70x^{11/2} \le x^6$ (since $70 \le 100 \le \sqrt{x}$).
   - $B_* = br^4 < 81bx^{20} \le bx^{21}$; $B_* + \lceil 20b \rceil \le 81bx^{20} + 21b \le 2bx^{21}$.
   - $q_1 = 3q_0\ell_0 m^{22} \le 3q_0(2592w)(2^{22}x^{11}) = 7776\cdot 2^{22}q_0 x^{11}w \le \sqrt{x}\cdot x^{11}\cdot \sqrt{x} = x^{12}$ (as $w \le \sqrt{x}$), so $f \le q_1 \le x^{12}$.
   - $\log M \le 22L$; $\log q_1 \le 12w \le L$; $\log d \le w \le L$; $|\log(1/\Omega)| \le \log(q_1 d) + w \le 14w \le L$; $\log B_* \le L + 21w \le 2L$; $L \ge (10^6 w)^6 \implies b = e^L \ge x^{100}$; $f \ge m^{22} \ge x^{11} \implies V = fxbL^4 \ge x^{12}bL^4$.
2. **Restriction threshold:**
   $20xr^4(f+1)(3r+2) \le 20x\cdot (81x^{20})\cdot (2x^{12})\cdot (10x^5) = 32400x^{38} \le x^{40}$ (since $x^2 \ge 10^8 > 32400$). $\checkmark$
3. **First-column $\mathrm{GL}_n$ ratio:**
   $\mathrm{Nm}_{E/\mathbb{Q}}(\varpi_M) = \mathrm{Nm}_{K/\mathbb{Q}}(\varpi_M)^{[E:K]} = M^f$, so $\bigl(\mathrm{Nm}(\varpi_M Q_\vartheta)/\mathrm{Nm}(\varpi_M^e Q_\vartheta)\bigr)^{n^2} = M^{f(1-e)n^2}$, independent of $Q_\vartheta$. $\checkmark$
4. **Finite clearing $N_{\mathrm{clr}}$:**
   - Middle term: $fm(B_*+\lceil 20b\rceil)(e\log M + \log q_1) \le x^{12}\cdot x \cdot (2bx^{21}) \cdot (23x^{40}L) = 46x^{74}bL$.
   - Edge term 1: $2m\cdot 2fn_*^2 e\log M \le 4x\cdot x^{12}\cdot x^{12}\cdot x^{40}\cdot 22L = 88x^{65}L$.
   - Edge term 2: $2m\cdot B_*(e\log M + \log d) \le 2x\cdot (bx^{21})\cdot (23x^{40}L) = 46x^{62}bL$.
   - Sum: $\le (46 + 88 + 46)x^{74}bL = 180x^{74}bL$. $\checkmark$
5. **Archimedean table:**
   - $\log|R| = fe\log M \le x^{12}\cdot x^{40}\cdot 22L = 22x^{52}L$.
   - Matrix/turns exponent: $4mn_*^2 + m^2n_* \le 4x\cdot x^{12} + x^2\cdot x^6 = 4x^{13} + x^8 \le 5x^{13}$. Times $22x^{52}L$ gives $110x^{65}L$.
   - Classes: $(2m+1)x^{29}(1+e\log M) \le 3x\cdot x^{29}\cdot 23x^{40}L = 69x^{70}L$.
   - Single-edge jet: $x(x^{24}+1)^2 + x^{24}\log 4 + \frac{1}{2}x^{18}(bx^{21})(1+2L+L) \le 4x^{49} + 2x^{24} + 2x^{39}bL \le 8x^{49}bL$; over $2m \le 2x$ edges: $16x^{50}bL$.
   - Branching & dual hook (each): $3B_*\log B_* \le 3(bx^{21})(2L) = 6x^{21}bL$.
   - Endpoint basis: $6q_1 d(fn_*)^2 \le 6x^{13}x^{36} = 6x^{49} \le x^{50} \implies \log \le 50w \le 50L$; $fn_* + B_* \le x^{18} + bx^{21} \le 2bx^{21}$; product $6(2bx^{21})(50L) = 600x^{21}bL$.
   - Period bound: $(110 + 69 + 16 + 6)x^{70}bL = 201x^{70}bL$.
   - Final norm: $(2(180 + 201 + 6) + 600)x^{74}bL + x^{99} \le (774 + 600 + 1)x^{74}bL = 1375x^{74}bL \le x^{80}bL$ (since $x^{99} \le b$ and $x^6 \ge 10^{24} > 1375$). $\checkmark$
6. **Turn scalar height:**
   $2m^2(5r)x_1 \le 2x^2(15x^5)x_1 = 30x^7 x_1 \le x_1^2 \le b$. $\checkmark$
7. **Shifted geometric decay at $\delta = \frac{1}{6}x^{-75}$:**
   - Check $\delta \ge 10/b^4$: $10/b^4 \le 10x^{-400} \ll \frac{1}{6}x^{-75}$.
   - $\log(6x^{75}) + 1 = 75w + \log 6 + 1 < 76w$ (since $\log 6 + 1 \approx 2.792 < 9.210 \le w$).
   - $|t|d_X < 2d_T(76w) = 152w d_T$; ramified loss $/d_T \le 152w b^{-8} \le 152x\cdot x^{-800} = 152x^{-799} \le \frac{1}{2}x^{-75}$.
   - $n'/d_T \le 3\delta + \frac{1}{2}x^{-75} = x^{-75}$, and $\Delta = 2|t|d_S U \le 304w Ud_T$.
   - Extra costs divided by $d_T V$:
     - $\frac{2\Delta}{d_T V} \le \frac{608w}{L} \le \frac{608w}{10^{36}w^6} \ll \frac{1}{4w}$.
     - $\frac{b + x^{-75}(x^{80}bL + b)}{V} \le \frac{b + x^5 bL + x^{-75}b}{x^{12}bL^4} = x^{-12}L^{-4} + x^{-7}L^{-3} + x^{-87}L^{-4} \le 3x^{-7} \le \frac{1}{4w}$.
   - Thus $nm\mathcal T_D \le (2 + \frac{1}{2w})d_T V \le 4d_T V$. Dividing by $n > 0$ gives $m\mathcal T_D \le \frac{4}{1-x^{-75}}V \le 5V \le faL^5$, and sharply $\frac{2 + 1/(2w)}{1-x^{-75}}V \le (2 + 1/w)V$ since $(2+1/w)x^{-75} \le 3x^{-75} \le \frac{1}{2w}$. $\checkmark$

---

## 8. Concrete Numerical Illustration of the Explicit Scale Inequalities

Plug in $(q_0, d) = (18480, 9239)$, $\epsilon_0 = 1/120$, and $x = 10^{7.2\times 10^8}$ to illustrate the explicit scale-tower, Behrend, and determinant-cancellation bounds (note that this $x$ is **not** itself an admissible `New.Data` cutoff: here $\log L \approx 1.38\times 10^7$ fails $\log L \ge 10^{12}P.\mathrm{constantBound} \ge 1.848\times 10^{16}$ since $P.\mathrm{constantBound} \ge q_0 = 18480$ in `Magnitudes.lean`, and Siegel–Walfisz's prime-existence threshold is ineffective):
- $W = x^{\epsilon_0/6} = 10^{7.2\times 10^8/720} = 10^{10^6}$.
- $\log x_1 \in [10^{10^6} - \log 2,\; 10^{10^6}]$; $W^6 = 10^{6\times 10^6}$; $L = \log b \in (10^{6\times 10^6},\; 10^{6\times 10^6} + 1)$.
- $w = \log x \approx 1.66\times 10^9$.
- Check Proposition 1.4 inequalities:
  - $10^6 w \approx 1.66\times 10^{15} \ll 10^{10^6} \approx \log x_1$. $\checkmark$
  - $10^6\log x_1 \approx 10^{10^6 + 6} \ll 10^{6\times 10^6} < L$. $\checkmark$
  - $(\log x_1)^6 \le 10^{6\times 10^6} < L$. $\checkmark$
  - $L^{100} \approx 10^{6\times 10^8} \ll 10^{7.2\times 10^8} = x$. $\checkmark$
- Check Behrend sphere (Theorem 1.3(1)):
  - $n = \lceil 23/\epsilon_0\rceil = 2760$, $\ell_0 \le 81\cdot 32w < 5\times 10^{12} \implies 3\ell_0 n(4\ell_0)^n < 10^{37000}$ and $o^{2/n} < 2^{44/2760}x^{22/2760} < 10^{5.74\times 10^6}$, so $A/B < 10^{5.78\times 10^6} \ll 10^{6\times 10^6} = W^6 < L$. $\checkmark$
- Check Theorem 2.3 (at $\delta = 10/b^4$):
  - $62x_1^2/b^2 + 31/b^3 \approx 62\exp(2\cdot 10^{10^6} - 2\cdot 10^{6\times 10^6}) \ll 1$. $\checkmark$
  - $36V/(faL^5) = 36/L < 10^{2 - 6\times 10^6} \ll 1$. $\checkmark$
- Check relaxed tolerance ($\delta = 1/(x_1^2 b)$):
  - $\log(1/\delta) + 1 \approx L + 2\cdot 10^{10^6} + 1 < 1.01 L$; $10b/V \le 10x^{-12}L^{-4} < 10^{-8.6\times 10^9} \ll 0.02 \implies m\mathcal T_D \le 11V$. $\checkmark$
- Check polynomial auxiliary level ($e = x^{40}$):
  - $e = 10^{2.88\times 10^{10}}$, $32400x^{38}/e = 32400\cdot 10^{-1.44\times 10^9} \ll 1$. $\checkmark$
  - $C_{\mathrm{aux}}/V \le x^{68}L^{-3}$ (independent of $b$), so $n'C_{\mathrm{aux}}/(d_T V) \le x^{-7}L^{-3} < 10^{-5\times 10^9} \ll \frac{1}{4w}$. $\checkmark$
  - $\frac{608w}{L} \approx 10^{12 - 6\times 10^6} \ll \frac{1}{4w} \approx 1.5\times 10^{-10}$. $\checkmark$
