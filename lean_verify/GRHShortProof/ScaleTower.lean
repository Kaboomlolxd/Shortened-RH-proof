import Mathlib

/-!
# Section 2 & Section 6 Scale Tower Verification (`RH_GRH_Short_Proof.tex`)

Formally verifies every quantitative inequality in the four-tier scale hierarchy and the
polynomial deep-level optimization `k_grid = ⌈x^40⌉` (which drops `C_aux` from `x_1^2 b^2` to
`x^80 b L`, relaxes spreading precision to `x^(-75)`, and saves a factor of `L = log b` in the
greedy index).

Zero `sorry`s, zero custom axioms.
-/

namespace GRHShortProof

/-- Parameters at a large admissible datum `D` obeying the four-tier hierarchy (Eq. 2.1). -/
structure ScaleData where
  x : ℝ
  x₁ : ℝ
  b : ℝ
  L : ℝ
  m : ℝ
  r : ℝ
  k : ℝ
  f : ℝ
  a : ℝ
  M : ℝ
  q₁ : ℝ
  b₁ : ℝ
  k_grid : ℝ
  ν_loc : ℝ
  hx : 200 ≤ x
  hx₁ : 2 ≤ x₁
  hL_eq : L = Real.log b
  hL_ge : 12 ≤ L
  hL_logx : 800 * Real.log x ≤ L
  hL_logx₁ : 4 * Real.log x₁ ≤ L
  hb_pos : 1 ≤ b
  ha_eq : a = x * b
  hm_pos : 0 < m
  hm_upper : m ≤ 2 * x
  hr_pos : 0 < r
  hr_upper : r ≤ 3 * x ^ 5
  hk_pos : 0 < k
  hf_ge : x ^ 11 ≤ f
  hf_upper : f ≤ x ^ 12
  hb₁_pos : 0 < b₁
  hb₁_upper : b₁ ≤ 2 * b
  hkgrid_ge : x ^ 40 ≤ k_grid
  hkgrid_upper : k_grid ≤ 2 * x ^ 40
  hM_lower : b ^ 20 ≤ M
  hM_upper : Real.log M ≤ 22 * L
  hM_pos : 1 ≤ M
  hq₁_pos : 1 ≤ q₁
  hq₁_log : Real.log q₁ ≤ L
  hν_pos : 1 ≤ ν_loc
  hν_log : Real.log ν_loc ≤ 288 * f * (m * r) ^ 2 * k_grid * (22 * L) + b₁ * r ^ 4 * (k_grid * (22 * L) + L)

namespace ScaleData

/-- Error budget `U = f * a * L^3`. -/
def U (D : ScaleData) : ℝ := D.f * D.a * D.L ^ 3

/-- Error budget `V = f * a * L^4`. -/
def V (D : ScaleData) : ℝ := D.f * D.a * D.L ^ 4

/-- Auxiliary completion norm budget `C_aux = x^80 * b * L`. -/
def C_aux (D : ScaleData) : ℝ := D.x ^ 80 * D.b * D.L

/-- Greedy index per dimension `J = 10 * U * log(1 + 8 * x^75)`. -/
noncomputable def J (D : ScaleData) : ℝ := 10 * D.U * Real.log (1 + 8 * D.x ^ 75)

lemma x_pos (D : ScaleData) : 0 < D.x := by linarith [D.hx]
lemma L_pos (D : ScaleData) : 0 < D.L := by linarith [D.hL_ge]
lemma b_pos (D : ScaleData) : 0 < D.b := by linarith [D.hb_pos]
lemma a_pos (D : ScaleData) : 0 < D.a := by
  rw [D.ha_eq]; have := D.x_pos; have := D.b_pos; positivity

lemma f_pos (D : ScaleData) : 0 < D.f := by
  have hx : 0 < D.x := D.x_pos
  have : 0 < D.x ^ 11 := by positivity
  linarith [D.hf_ge]

lemma U_pos (D : ScaleData) : 0 < D.U := by
  unfold U; have := D.f_pos; have := D.a_pos; have := D.L_pos; positivity

lemma V_pos (D : ScaleData) : 0 < D.V := by
  unfold V; have := D.f_pos; have := D.a_pos; have := D.L_pos; positivity

lemma V_eq_U_mul_L (D : ScaleData) : D.V = D.U * D.L := by
  unfold V U; ring

/-- `V ≥ x^12 * b * L^4` (used in Theorem 2.5 Master Cancellation). -/
lemma V_lower (D : ScaleData) : D.x ^ 12 * D.b * D.L ^ 4 ≤ D.V := by
  unfold V
  rw [D.ha_eq]
  have hx : 0 ≤ D.x := le_of_lt D.x_pos
  have hb : 0 ≤ D.b := le_of_lt D.b_pos
  have hL : 0 ≤ D.L ^ 4 := by positivity
  have h1 : D.x ^ 11 * (D.x * D.b) ≤ D.f * (D.x * D.b) :=
    mul_le_mul_of_nonneg_right D.hf_ge (by positivity)
  have h2 : D.x ^ 12 * D.b = D.x ^ 11 * (D.x * D.b) := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 hL

/-- `b ≤ V` (used in Theorem 2.5 Master Cancellation). -/
lemma b_le_V (D : ScaleData) : D.b ≤ D.V := by
  have h1 : 1 ≤ D.x ^ 12 := one_le_pow₀ (by linarith [D.hx])
  have h2 : 1 ≤ D.L ^ 4 := one_le_pow₀ (by linarith [D.hL_ge])
  have hb : 0 ≤ D.b := le_of_lt D.b_pos
  have h12 : 1 ≤ D.x ^ 12 * D.L ^ 4 := by nlinarith
  have h3 : D.b ≤ D.x ^ 12 * D.b * D.L ^ 4 := by nlinarith
  exact le_trans h3 D.V_lower

/-- **Eq. (2.2) Nonnegativity of each summand of `H`:**
    if `S(y, τ) ≤ 4 y log x₁`, `log Ω ≤ L`, and `j(y) ≥ y log(M / Ω)`, then `S(y, τ) ≤ j(y)`. -/
lemma mainHeight_term_nonneg (D : ScaleData) {y S_val j_val Ω : ℝ}
    (hy : 0 ≤ y) (hΩ_pos : 0 < Ω) (hlogΩ : Real.log Ω ≤ D.L)
    (hS : S_val ≤ 4 * y * Real.log D.x₁)
    (hj : y * Real.log (D.M / Ω) ≤ j_val) :
    0 ≤ j_val - S_val := by
  have hb_pos : 0 < D.b := D.b_pos
  have hM_pos : 0 < D.M := by linarith [D.hM_pos]
  have hlogM : 20 * D.L ≤ Real.log D.M := by
    have hpow : Real.log (D.b ^ 20) ≤ Real.log D.M :=
      Real.log_le_log (by positivity) D.hM_lower
    rw [Real.log_pow] at hpow
    push_cast at hpow
    linarith [D.hL_eq]
  have hdiv : Real.log (D.M / Ω) = Real.log D.M - Real.log Ω :=
    Real.log_div (ne_of_gt hM_pos) (ne_of_gt hΩ_pos)
  have h19 : 19 * D.L ≤ Real.log (D.M / Ω) := by linarith
  have hS' : S_val ≤ y * D.L := by
    have h4 : y * (4 * Real.log D.x₁) ≤ y * D.L := mul_le_mul_of_nonneg_left D.hL_logx₁ hy
    linarith
  have hL_nonneg : 0 ≤ D.L := le_of_lt D.L_pos
  have hstep : y * D.L ≤ y * Real.log (D.M / Ω) :=
    mul_le_mul_of_nonneg_left (by linarith) hy
  linarith

/-- **Proposition 6.2(1) Polynomial Deep-Level Bound:**
    `k_req = x * 20 * r^4 * (f + 1) * (3 * r + 2) ≤ x^40 ≤ k_grid`. -/
lemma k_req_le_k_grid (D : ScaleData) :
    D.x * 20 * D.r ^ 4 * (D.f + 1) * (3 * D.r + 2) ≤ D.k_grid := by
  have hx : 200 ≤ D.x := D.hx
  have hx_pos : 0 < D.x := D.x_pos
  have hf_nn : 0 ≤ D.f := le_of_lt D.f_pos
  have hr_nn : 0 ≤ D.r := le_of_lt D.hr_pos
  have hr2 : D.r ^ 2 ≤ 9 * D.x ^ 10 := by
    have h := mul_le_mul D.hr_upper D.hr_upper hr_nn (by positivity)
    linarith
  have hr4 : D.r ^ 4 ≤ 81 * D.x ^ 20 := by
    have h := mul_le_mul hr2 hr2 (by positivity) (by positivity)
    have heq : D.r ^ 4 = D.r ^ 2 * D.r ^ 2 := by ring
    have heq2 : (9 * D.x ^ 10) * (9 * D.x ^ 10) = 81 * D.x ^ 20 := by ring
    linarith
  have hx12 : 1 ≤ D.x ^ 12 := one_le_pow₀ (by linarith)
  have hf1 : D.f + 1 ≤ 2 * D.x ^ 12 := by linarith [D.hf_upper]
  have hx5 : 2 ≤ D.x ^ 5 := by
    have h1 : 1 ≤ D.x ^ 4 := one_le_pow₀ (by linarith)
    have h2 : D.x ^ 5 = D.x * D.x ^ 4 := by ring
    nlinarith
  have hr3 : 3 * D.r + 2 ≤ 10 * D.x ^ 5 := by linarith [D.hr_upper]
  have hleft : D.x * 20 * D.r ^ 4 ≤ 1620 * D.x ^ 21 := by
    have h := mul_le_mul_of_nonneg_left hr4 (show 0 ≤ D.x * 20 by positivity)
    linarith
  have hright : (D.f + 1) * (3 * D.r + 2) ≤ 20 * D.x ^ 17 := by
    have h := mul_le_mul hf1 hr3 (by positivity) (by positivity)
    have heq : (2 * D.x ^ 12) * (10 * D.x ^ 5) = 20 * D.x ^ 17 := by ring
    linarith
  have hprod : D.x * 20 * D.r ^ 4 * ((D.f + 1) * (3 * D.r + 2)) ≤ 32400 * D.x ^ 38 := by
    have h := mul_le_mul hleft hright (by positivity) (by positivity)
    have heq : (1620 * D.x ^ 21) * (20 * D.x ^ 17) = 32400 * D.x ^ 38 := by ring
    linarith
  have hx2 : 32400 ≤ D.x ^ 2 := by nlinarith
  have h38 : 32400 * D.x ^ 38 ≤ D.x ^ 40 := by
    have h := mul_le_mul_of_nonneg_right hx2 (show 0 ≤ D.x ^ 38 by positivity)
    have heq : D.x ^ 2 * D.x ^ 38 = D.x ^ 40 := by ring
    linarith
  have hreassoc :
      D.x * 20 * D.r ^ 4 * (D.f + 1) * (3 * D.r + 2) =
      D.x * 20 * D.r ^ 4 * ((D.f + 1) * (3 * D.r + 2)) := by ring
  linarith [D.hkgrid_ge]

/-- **Bridge D / Proposition 6.2(2) Denominator Log-Norm Bound:**
    `2 f m b₁ r^4 (k_grid log M + log q₁) + 2 m log ν_loc ≤ x^80 b L = C_aux`,
    where `ν_loc = (M^{k_grid})^{2f(2n_m)^2} (M^{k_grid} d)^{b₁ r^4}` (`2n_m ≤ 6mr`). -/
lemma log_Nden_le_Caux (D : ScaleData) :
    2 * D.f * D.m * D.b₁ * D.r ^ 4 * (D.k_grid * Real.log D.M + Real.log D.q₁) +
      2 * D.m * Real.log D.ν_loc ≤ D.C_aux := by
  have hx : 200 ≤ D.x := D.hx
  have hx_pos : 0 < D.x := D.x_pos
  have hb_pos : 0 < D.b := D.b_pos
  have hL_pos : 0 < D.L := D.L_pos
  have hf_nn : 0 ≤ D.f := le_of_lt D.f_pos
  have hm_nn : 0 ≤ D.m := le_of_lt D.hm_pos
  have hb₁_nn : 0 ≤ D.b₁ := le_of_lt D.hb₁_pos
  have hr_nn : 0 ≤ D.r := le_of_lt D.hr_pos
  have hk_nn : 0 ≤ D.k_grid := by
    have : 0 ≤ D.x ^ 40 := by positivity
    linarith [D.hkgrid_ge]
  have hr2 : D.r ^ 2 ≤ 9 * D.x ^ 10 := by
    have h := mul_le_mul D.hr_upper D.hr_upper hr_nn (by positivity)
    linarith
  have hr4 : D.r ^ 4 ≤ 81 * D.x ^ 20 := by
    have h := mul_le_mul hr2 hr2 (by positivity) (by positivity)
    have heq : D.r ^ 4 = D.r ^ 2 * D.r ^ 2 := by ring
    have heq2 : (9 * D.x ^ 10) * (9 * D.x ^ 10) = 81 * D.x ^ 20 := by ring
    linarith
  -- Bound the prefix `f * m * b₁ * r^4 ≤ 324 * x^33 * b`
  have hfm : D.f * D.m ≤ 2 * D.x ^ 13 := by
    have h := mul_le_mul D.hf_upper D.hm_upper (le_of_lt D.hm_pos) (by positivity)
    have heq : D.x ^ 12 * (2 * D.x) = 2 * D.x ^ 13 := by ring
    linarith
  have hbr4 : D.b₁ * D.r ^ 4 ≤ 162 * D.x ^ 20 * D.b := by
    have h := mul_le_mul D.hb₁_upper hr4 (by positivity) (by positivity)
    have heq : (2 * D.b) * (81 * D.x ^ 20) = 162 * D.x ^ 20 * D.b := by ring
    linarith
  have hpref : D.f * D.m * D.b₁ * D.r ^ 4 ≤ 324 * D.x ^ 33 * D.b := by
    have h := mul_le_mul hfm hbr4 (by positivity) (by positivity)
    have heq1 : D.f * D.m * D.b₁ * D.r ^ 4 = (D.f * D.m) * (D.b₁ * D.r ^ 4) := by ring
    have heq2 : (2 * D.x ^ 13) * (162 * D.x ^ 20 * D.b) = 324 * D.x ^ 33 * D.b := by ring
    linarith
  -- Bound `k_grid * log M + log q₁ ≤ 45 * x^40 * L`
  have hlogM_nn : 0 ≤ Real.log D.M := Real.log_nonneg D.hM_pos
  have hlogq_nn : 0 ≤ Real.log D.q₁ := Real.log_nonneg D.hq₁_pos
  have hklogM : D.k_grid * Real.log D.M ≤ 44 * D.x ^ 40 * D.L := by
    have h := mul_le_mul D.hkgrid_upper D.hM_upper hlogM_nn (by positivity)
    have heq : (2 * D.x ^ 40) * (22 * D.L) = 44 * D.x ^ 40 * D.L := by ring
    linarith
  have hx40_ge1 : 1 ≤ D.x ^ 40 := one_le_pow₀ (by linarith)
  have hbrack : D.k_grid * Real.log D.M + Real.log D.q₁ ≤ 45 * D.x ^ 40 * D.L := by
    have hL1 : D.L ≤ D.x ^ 40 * D.L := by nlinarith
    linarith [D.hq₁_log]
  have hterm1 :
      2 * D.f * D.m * D.b₁ * D.r ^ 4 * (D.k_grid * Real.log D.M + Real.log D.q₁) ≤
      29160 * D.x ^ 73 * D.b * D.L := by
    have h := mul_le_mul hpref hbrack (by positivity) (by positivity)
    have heq1 :
        2 * D.f * D.m * D.b₁ * D.r ^ 4 * (D.k_grid * Real.log D.M + Real.log D.q₁) =
        2 * ((D.f * D.m * D.b₁ * D.r ^ 4) * (D.k_grid * Real.log D.M + Real.log D.q₁)) := by ring
    have heq2 : 2 * ((324 * D.x ^ 33 * D.b) * (45 * D.x ^ 40 * D.L)) = 29160 * D.x ^ 73 * D.b * D.L := by ring
    linarith
  -- Bound `2 * m * log ν_loc ≤ 79848 * x^73 * b * L`
  have hm2 : D.m ^ 2 ≤ 4 * D.x ^ 2 := by
    have h := mul_le_mul D.hm_upper D.hm_upper hm_nn (by positivity)
    have heq1 : D.m ^ 2 = D.m * D.m := by ring
    have heq2 : (2 * D.x) * (2 * D.x) = 4 * D.x ^ 2 := by ring
    linarith
  have hmr2 : (D.m * D.r) ^ 2 ≤ 36 * D.x ^ 12 := by
    have h := mul_le_mul hm2 hr2 (by positivity) (by positivity)
    have heq1 : (D.m * D.r) ^ 2 = D.m ^ 2 * D.r ^ 2 := by ring
    have heq2 : (4 * D.x ^ 2) * (9 * D.x ^ 10) = 36 * D.x ^ 12 := by ring
    linarith
  have hfmr2 : D.f * (D.m * D.r) ^ 2 ≤ 36 * D.x ^ 24 := by
    have h := mul_le_mul D.hf_upper hmr2 (by positivity) (by positivity)
    have heq : D.x ^ 12 * (36 * D.x ^ 12) = 36 * D.x ^ 24 := by ring
    linarith
  have hk22L : D.k_grid * (22 * D.L) ≤ 44 * D.x ^ 40 * D.L := by
    have h := mul_le_mul_of_nonneg_right D.hkgrid_upper (show 0 ≤ 22 * D.L by positivity)
    have heq : (2 * D.x ^ 40) * (22 * D.L) = 44 * D.x ^ 40 * D.L := by ring
    linarith
  have hk22L_plus : D.k_grid * (22 * D.L) + D.L ≤ 45 * D.x ^ 40 * D.L := by
    have hL1 : D.L ≤ D.x ^ 40 * D.L := by nlinarith
    linarith
  have hν_part1 : 288 * D.f * (D.m * D.r) ^ 2 * D.k_grid * (22 * D.L) ≤ 456192 * D.x ^ 64 * D.L := by
    have h := mul_le_mul hfmr2 hk22L (by positivity) (by positivity)
    have heq1 :
        288 * D.f * (D.m * D.r) ^ 2 * D.k_grid * (22 * D.L) =
        288 * ((D.f * (D.m * D.r) ^ 2) * (D.k_grid * (22 * D.L))) := by ring
    have heq2 : 288 * ((36 * D.x ^ 24) * (44 * D.x ^ 40 * D.L)) = 456192 * D.x ^ 64 * D.L := by ring
    linarith
  have hν_part2 : D.b₁ * D.r ^ 4 * (D.k_grid * (22 * D.L) + D.L) ≤ 7290 * D.x ^ 60 * D.b * D.L := by
    have h := mul_le_mul hbr4 hk22L_plus (by positivity) (by positivity)
    have heq : (162 * D.x ^ 20 * D.b) * (45 * D.x ^ 40 * D.L) = 7290 * D.x ^ 60 * D.b * D.L := by ring
    linarith
  have hν_p1_b : 456192 * D.x ^ 64 * D.L ≤ 456192 * D.x ^ 64 * D.b * D.L := by
    have h1 : D.x ^ 64 ≤ D.x ^ 64 * D.b := by
      have : 0 ≤ D.x ^ 64 := by positivity
      nlinarith [D.hb_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hL_pos)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 456192 by norm_num)
    have heq1 : 456192 * (D.x ^ 64 * D.L) = 456192 * D.x ^ 64 * D.L := by ring
    have heq2 : 456192 * (D.x ^ 64 * D.b * D.L) = 456192 * D.x ^ 64 * D.b * D.L := by ring
    linarith
  have hν_p2_x : 7290 * D.x ^ 60 * D.b * D.L ≤ 7290 * D.x ^ 64 * D.b * D.L := by
    have hx4 : 1 ≤ D.x ^ 4 := one_le_pow₀ (by linarith)
    have h1 : D.x ^ 60 ≤ D.x ^ 64 := by
      have heq : D.x ^ 64 = D.x ^ 60 * D.x ^ 4 := by ring
      have : 0 ≤ D.x ^ 60 := by positivity
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D.b * D.L by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 7290 by norm_num)
    have heq1 : 7290 * (D.x ^ 60 * (D.b * D.L)) = 7290 * D.x ^ 60 * D.b * D.L := by ring
    have heq2 : 7290 * (D.x ^ 64 * (D.b * D.L)) = 7290 * D.x ^ 64 * D.b * D.L := by ring
    linarith
  have hlogν_ub : Real.log D.ν_loc ≤ 463482 * D.x ^ 64 * D.b * D.L := by
    have hsum_eq :
        456192 * D.x ^ 64 * D.b * D.L + 7290 * D.x ^ 64 * D.b * D.L =
        463482 * D.x ^ 64 * D.b * D.L := by ring
    linarith [D.hν_log, hν_part1, hν_part2, hν_p1_b, hν_p2_x, hsum_eq]
  have hlogν_nn : 0 ≤ Real.log D.ν_loc := Real.log_nonneg D.hν_pos
  have hterm2_raw : 2 * D.m * Real.log D.ν_loc ≤ 1853928 * D.x ^ 65 * D.b * D.L := by
    have h2m : 2 * D.m ≤ 4 * D.x := by linarith [D.hm_upper]
    have h := mul_le_mul h2m hlogν_ub hlogν_nn (by positivity)
    have heq : (4 * D.x) * (463482 * D.x ^ 64 * D.b * D.L) = 1853928 * D.x ^ 65 * D.b * D.L := by ring
    linarith
  have hterm2 : 2 * D.m * Real.log D.ν_loc ≤ 1853928 * D.x ^ 73 * D.b * D.L := by
    have hx8 : 1 ≤ D.x ^ 8 := one_le_pow₀ (by linarith)
    have h1 : D.x ^ 65 ≤ D.x ^ 73 := by
      have heq : D.x ^ 73 = D.x ^ 65 * D.x ^ 8 := by ring
      have : 0 ≤ D.x ^ 65 := by positivity
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D.b * D.L by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1853928 by norm_num)
    have heq1 : 1853928 * (D.x ^ 65 * (D.b * D.L)) = 1853928 * D.x ^ 65 * D.b * D.L := by ring
    have heq2 : 1853928 * (D.x ^ 73 * (D.b * D.L)) = 1853928 * D.x ^ 73 * D.b * D.L := by ring
    linarith
  -- Combine: `1883088 * x^73 * b * L ≤ x^80 * b * L = C_aux`
  have hx7 : 1883088 ≤ D.x ^ 7 := by
    have hx3 : 1883088 ≤ D.x ^ 3 := by
      have hx2 : 40000 ≤ D.x ^ 2 := by nlinarith
      have heq : D.x ^ 3 = D.x * D.x ^ 2 := by ring
      nlinarith
    have hx4 : 1 ≤ D.x ^ 4 := one_le_pow₀ (by linarith)
    have heq : D.x ^ 7 = D.x ^ 3 * D.x ^ 4 := by ring
    nlinarith
  have hfinal : 1883088 * D.x ^ 73 * D.b * D.L ≤ D.C_aux := by
    unfold C_aux
    have h := mul_le_mul_of_nonneg_right hx7 (show 0 ≤ D.x ^ 73 * D.b * D.L by positivity)
    have heq : D.x ^ 7 * (D.x ^ 73 * D.b * D.L) = D.x ^ 80 * D.b * D.L := by ring
    have heq2 : 1883088 * (D.x ^ 73 * D.b * D.L) = 1883088 * D.x ^ 73 * D.b * D.L := by ring
    linarith
  have hsum_final :
      29160 * D.x ^ 73 * D.b * D.L + 1853928 * D.x ^ 73 * D.b * D.L =
      1883088 * D.x ^ 73 * D.b * D.L := by ring
  linarith

/-- **Theorem 2.5 Codimension Absorption:**
    if `n' ≤ d_T / x^75`, then `n' * (C_aux + b) ≤ d_T * V`. -/
lemma codim_error_le_V (D : ScaleData) {n' d_T : ℝ}
    (hdT : 0 ≤ d_T) (hn' : n' ≤ d_T / D.x ^ 75) :
    n' * (D.C_aux + D.b) ≤ d_T * D.V := by
  have hx : 200 ≤ D.x := D.hx
  have hx_pos : 0 < D.x := D.x_pos
  have hb_pos : 0 < D.b := D.b_pos
  have hL_ge : 12 ≤ D.L := D.hL_ge
  have hx80 : 1 ≤ D.x ^ 80 * D.L := by
    have : 1 ≤ D.x ^ 80 := one_le_pow₀ (by linarith)
    nlinarith
  have hCb : D.C_aux + D.b ≤ 2 * D.x ^ 80 * D.b * D.L := by
    unfold C_aux
    have : D.b ≤ D.x ^ 80 * D.b * D.L := by nlinarith
    linarith
  have hstep1 : n' * (D.C_aux + D.b) ≤ (d_T / D.x ^ 75) * (2 * D.x ^ 80 * D.b * D.L) := by
    have h1 : n' * (D.C_aux + D.b) ≤ (d_T / D.x ^ 75) * (D.C_aux + D.b) :=
      mul_le_mul_of_nonneg_right hn' (by unfold C_aux; positivity)
    have h2 : (d_T / D.x ^ 75) * (D.C_aux + D.b) ≤ (d_T / D.x ^ 75) * (2 * D.x ^ 80 * D.b * D.L) :=
      mul_le_mul_of_nonneg_left hCb (by positivity)
    exact le_trans h1 h2
  have hsimp : (d_T / D.x ^ 75) * (2 * D.x ^ 80 * D.b * D.L) = d_T * (2 * D.x ^ 5 * D.b * D.L) := by
    have hx75 : D.x ^ 75 ≠ 0 := by positivity
    field_simp
  have h2x5 : 2 * D.x ^ 5 ≤ D.x ^ 12 := by
    have hx7 : 2 ≤ D.x ^ 7 := by
      have : 1 ≤ D.x ^ 6 := one_le_pow₀ (by linarith)
      have heq : D.x ^ 7 = D.x * D.x ^ 6 := by ring
      nlinarith
    have heq : D.x ^ 12 = D.x ^ 7 * D.x ^ 5 := by ring
    have : 0 ≤ D.x ^ 5 := by positivity
    nlinarith
  have hL4 : D.L ≤ D.L ^ 4 := by
    have h1 : 1 ≤ D.L ^ 3 := one_le_pow₀ (by linarith)
    have heq : D.L ^ 4 = D.L * D.L ^ 3 := by ring
    nlinarith
  have hinner : 2 * D.x ^ 5 * D.b * D.L ≤ D.x ^ 12 * D.b * D.L ^ 4 := by
    have h1 : 2 * D.x ^ 5 * D.b ≤ D.x ^ 12 * D.b := mul_le_mul_of_nonneg_right h2x5 (le_of_lt hb_pos)
    exact mul_le_mul h1 hL4 (by linarith) (by positivity)
  have hV : d_T * (2 * D.x ^ 5 * D.b * D.L) ≤ d_T * D.V :=
    mul_le_mul_of_nonneg_left (le_trans hinner D.V_lower) hdT
  linarith

/-- **Theorem 2.5 Greedy Index Absorption:**
    `J = 10 * U * log(1 + 8 * x^75) ≤ U * L = V`. -/
lemma greedy_index_le_V (D : ScaleData) : D.J ≤ D.V := by
  unfold J
  rw [D.V_eq_U_mul_L]
  have hx : 200 ≤ D.x := D.hx
  have hx_pos : 0 < D.x := D.x_pos
  have hx75_ge1 : 1 ≤ D.x ^ 75 := one_le_pow₀ (by linarith)
  have hx5_ge9 : 9 ≤ D.x ^ 5 := by
    have : 1 ≤ D.x ^ 4 := one_le_pow₀ (by linarith)
    have heq : D.x ^ 5 = D.x * D.x ^ 4 := by ring
    nlinarith
  have harg : 1 + 8 * D.x ^ 75 ≤ D.x ^ 80 := by
    have heq : D.x ^ 80 = D.x ^ 5 * D.x ^ 75 := by ring
    nlinarith
  have hlog : Real.log (1 + 8 * D.x ^ 75) ≤ 80 * Real.log D.x := by
    have h1 : Real.log (1 + 8 * D.x ^ 75) ≤ Real.log (D.x ^ 80) :=
      Real.log_le_log (by positivity) harg
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have h10 : 10 * Real.log (1 + 8 * D.x ^ 75) ≤ D.L := by linarith [D.hL_logx]
  have hU : 0 ≤ D.U := le_of_lt D.U_pos
  nlinarith

/-- **Theorem 2.5 Final Budget Step:** `12 * V ≤ f * a * L^5`. -/
lemma twelve_V_le_budget (D : ScaleData) : 12 * D.V ≤ D.f * D.a * D.L ^ 5 := by
  unfold V
  have hfa : 0 ≤ D.f * D.a * D.L ^ 4 := by
    have := D.f_pos; have := D.a_pos; have := D.L_pos; positivity
  have heq : D.f * D.a * D.L ^ 5 = (D.f * D.a * D.L ^ 4) * D.L := by ring
  rw [heq]
  nlinarith [D.hL_ge]

end ScaleData

/-- **Pocket-Calculator Sanity Check (Table 2 of `Alpoge_Claude_RH_Primer.tex`):**
    verifies all exponent inequalities at `η = 1/120` and `log₁₀ x = 7200`. -/
theorem sanity_check_eta_120 :
    let η : ℚ := 1 / 120
    (0 < η ∧ η < 1 / 100) ∧
    (7 * η = 7 / 120 ∧ (1 : ℚ) / 2 - 7 * η = 53 / 120) ∧
    (37 + 1 < (40 : ℚ)) ∧
    ((725 : ℚ) / 10 < 80) ∧
    ((75 : ℚ) - 80 + 12 = 7) := by
  norm_num

end GRHShortProof
