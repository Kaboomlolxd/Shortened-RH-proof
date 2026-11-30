import Mathlib

set_option autoImplicit false

namespace PolynomialGrid

/-- For integral cutoffs x the deep-level restriction estimate uses
    20 x r⁴ (f + 1) (3r + 2). The exponent x⁴⁰ meets that threshold. -/
theorem restriction_threshold {x r f : ℕ}
    (hx : 200 ≤ x) (hr : r ≤ 3 * x ^ 5) (hf : f ≤ x ^ 12) :
    20 * x * r ^ 4 * (f + 1) * (3 * r + 2) ≤ x ^ 40 := by
  have hx₁ : 1 ≤ x := by omega
  have hx₁₂ : 1 ≤ x ^ 12 := one_le_pow₀ hx₁
  have hx₅ : 2 ≤ x ^ 5 := by
    calc
      2 ≤ 2 ^ 5 := by decide
      _ ≤ x ^ 5 := by
        gcongr
        omega
  have hr₄ : r ^ 4 ≤ 81 * x ^ 20 := by
    calc
      r ^ 4 ≤ (3 * x ^ 5) ^ 4 := by gcongr
      _ = 81 * x ^ 20 := by ring
  have hf' : f + 1 ≤ 2 * x ^ 12 := by omega
  have hr' : 3 * r + 2 ≤ 10 * x ^ 5 := by omega
  have hx₂ : 32400 ≤ x ^ 2 := by
    calc
      32400 ≤ 200 ^ 2 := by decide
      _ ≤ x ^ 2 := by gcongr
  calc
    20 * x * r ^ 4 * (f + 1) * (3 * r + 2)
        ≤ 20 * x * (81 * x ^ 20) * (2 * x ^ 12) * (10 * x ^ 5) := by gcongr
    _ = 32400 * x ^ 38 := by ring
    _ ≤ x ^ 2 * x ^ 38 := by gcongr
    _ = x ^ 40 := by ring

/-- The cost per missing direction at the polynomial level is x⁸⁰ b L + b.
    A missing fraction of x⁻⁷⁵ gives the cost displayed in the appendix. -/
theorem completion_cost {x b L missing d : ℝ}
    (hx : 0 < x) (hb : 0 ≤ b) (hL : 0 ≤ L) (h_missing : missing ≤ d / x ^ 75) :
    missing * (x ^ 80 * b * L + b) ≤ d * (x ^ 5 * b * L + b / x ^ 75) := by
  have hx_pow : x ^ 75 ≠ 0 := pow_ne_zero _ hx.ne'
  calc
    missing * (x ^ 80 * b * L + b)
        ≤ (d / x ^ 75) * (x ^ 80 * b * L + b) :=
      mul_le_mul_of_nonneg_right h_missing (by positivity)
    _ = d * (x ^ 5 * b * L + b / x ^ 75) := by
      field_simp [hx_pow, hx.ne']

/-- Determinant cancellation with the auxiliary, index, and scalar costs still visible.
    In the appendix Y = m T_D, A is the total auxiliary cost, and Δ is the index. -/
theorem determinant_payoff
    {d n H V b A Δ Y missingFraction errorFraction : ℝ}
    (hd : 0 < d) (hn : n ≤ d) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (h_fraction : missingFraction < 1) (h_error : 0 ≤ errorFraction)
    (h_rank : (1 - missingFraction) * d ≤ n)
    (h_compare : d * H ≤ n * (H - Y + V) + 2 * Δ + A + d * (b + V))
    (h_cost : 2 * Δ + A + d * b ≤ d * (errorFraction * V)) :
    Y ≤ ((2 + errorFraction) * V) / (1 - missingFraction) := by
  have h_den : 0 < 1 - missingFraction := by linarith
  have h_height : n * (H + V) ≤ d * (H + V) :=
    mul_le_mul_of_nonneg_right hn (add_nonneg hH hV)
  have h_Y : n * Y ≤ d * ((2 + errorFraction) * V) := by
    linarith only [h_compare, h_cost, h_height]
  apply (le_div_iff₀ h_den).2
  by_cases hY : 0 ≤ Y
  · have h_scaled : ((1 - missingFraction) * d) * Y ≤ d * ((2 + errorFraction) * V) :=
      (mul_le_mul_of_nonneg_right h_rank hY).trans h_Y
    refine le_of_mul_le_mul_left ?_ hd
    convert h_scaled using 1
    ring
  · have h_rhs : 0 ≤ (2 + errorFraction) * V := by positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hY) h_den.le).trans h_rhs

end PolynomialGrid

#print axioms PolynomialGrid.restriction_threshold
#print axioms PolynomialGrid.completion_cost
#print axioms PolynomialGrid.determinant_payoff
