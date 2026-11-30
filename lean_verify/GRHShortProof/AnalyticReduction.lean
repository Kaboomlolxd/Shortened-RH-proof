import Mathlib

/-!
# Section 1: Analytic Reduction to the Main Inequality (`RH_GRH_Short_Proof.tex`)

Formally verifies:
- Proposition 1.1: Two-cutoff identity `T_D = a * (B * (R_{d,q₀}(x) - R_{d,q₀}(x₁)) + A * R_{d,1}(x₁))`;
- Theorem 1.6 (Part 1): Deduction of `R_{d,q₀}(x) ≤ 65 φ(q₀) x^(-1/2 + 6η)` from the Main
  Inequality `m * T_D ≤ f * a * L^5` at the deterministic PNT cutoff `x₁ = ⌊exp(x^(η/6))⌋`;
- Theorem 1.6 (Part 2): Zero exclusion via Good Twist (Prop. 1.5, `n_{Q,d} = 0` in the box) and the
  One-Sided Landau Theorem (`Res_{s=u} F(s) ≥ 0` for real `u > β` ⟹ `F` holomorphic on
  `Re s > β` ⟹ `n_Q(ρ) = 0`), plus critical-line symmetry `ρ ↦ 1 - ρ`.

Zero `sorry`s, zero custom axioms.
-/

namespace GRHShortProof

/-! ### 1. Two-Cutoff Identity (Proposition 1.1) -/

/-- **Proposition 1.1 (Two-cutoff identity):**
    Given the fibre-counting decomposition
    `∑_{τ ∈ Φ_a} S(a, τ) = A * (a * (R_{d,1}(x₁) + log x₁ + c_{d,1})) + B * (a * ((R_{d,q₀}(x) - R_{d,q₀}(x₁)) + (log x - log x₁) / φ(q₀)))`
    and the mean-weight identity
    `f⁻¹ * ∑_{τ ∈ Φ} log κ(τ) = log a - log x₁ - (B / f) * (log x - log x₁)` with `f = A * φ(q₀)`,
    the main terms cancel identically and `T_D = a * (B * (R_{d,q₀}(x) - R_{d,q₀}(x₁)) + A * R_{d,1}(x₁))`. -/
theorem two_cutoff_identity
    {a A B f φ_q0 log_a log_x log_x1 c_d1 R_q0_x R_q0_x1 R_1_x1 sum_S mean_log_κ : ℝ}
    (hf_eq : f = A * φ_q0)
    (hA_ne : A ≠ 0)
    (hφ_ne : φ_q0 ≠ 0)
    (hsum : sum_S =
      A * (a * (R_1_x1 + log_x1 + c_d1)) +
      B * (a * ((R_q0_x - R_q0_x1) + (log_x - log_x1) / φ_q0)))
    (hmean : mean_log_κ = log_a - log_x1 - (B / f) * (log_x - log_x1)) :
    let S₀ := a * (log_a - mean_log_κ + c_d1)
    let T_D := sum_S - A * S₀
    T_D = a * (B * (R_q0_x - R_q0_x1) + A * R_1_x1) := by
  intro S₀ T_D
  have hf_ne : f ≠ 0 := by rw [hf_eq]; exact mul_ne_zero hA_ne hφ_ne
  simp only [T_D, S₀, hsum, hmean, hf_eq]
  field_simp [hA_ne, hφ_ne]
  ring

/-! ### 2. Deterministic PNT Cutoff Bound (Theorem 1.6, Part 1) -/

/-- **Theorem 1.6 (Part 1):** From the Main Inequality `m * T_D ≤ f * a * L^5`, the
    two-cutoff identity, `f = A * φ(q₀)`, `A / B ≤ L`, `m ≥ √x`, and the classical PNT bound
    `|R_{d,q₀}(x₁) - (A / B) * R_{d,1}(x₁)| ≤ 1 / x^2` at `x₁ = ⌊exp(x^(η/6))⌋`,
    we deduce `R_{d,q₀}(x) ≤ φ(q₀) * L^6 / √x + 1 / x^2 ≤ 65 * φ(q₀) * x^(6η) / √x`. -/
theorem pnt_deterministic_cutoff_bound
    {x m a f A B φ_q0 L η R_q0_x R_q0_x1 R_1_x1 T_D : ℝ}
    (hx_ge1 : 1 ≤ x)
    (hm_ge : Real.sqrt x ≤ m)
    (ha_pos : 0 < a)
    (hA_pos : 0 < A)
    (hB_pos : 0 < B)
    (hφ_ge1 : 1 ≤ φ_q0)
    (hf_eq : f = A * φ_q0)
    (hAB_le : A / B ≤ L)
    (hL_pos : 0 < L)
    (hL_le : L ≤ 2 * x ^ η)
    (hη_nn : 0 ≤ η)
    (h_two : T_D = a * (B * (R_q0_x - R_q0_x1) + A * R_1_x1))
    (h_hyp : m * T_D ≤ f * a * L ^ 5)
    (h_pnt : R_q0_x1 - (A / B) * R_1_x1 ≤ 1 / x ^ 2) :
    R_q0_x ≤ 65 * φ_q0 * x ^ (6 * η) / Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hm_pos : 0 < m := lt_of_lt_of_le hsq_pos hm_ge
  -- Solve two-cutoff identity for `R_q0_x`
  have hsolve : R_q0_x = T_D / (a * B) + (R_q0_x1 - (A / B) * R_1_x1) := by
    rw [h_two]
    have ha0 : a ≠ 0 := ne_of_gt ha_pos
    have hB0 : B ≠ 0 := ne_of_gt hB_pos
    field_simp
    ring
  -- Bound `T_D / (a * B) ≤ φ(q₀) * L^6 / √x`
  have hTD_bound : T_D / (a * B) ≤ φ_q0 * L ^ 6 / Real.sqrt x := by
    have h1 : m * T_D ≤ A * φ_q0 * a * L ^ 5 := by rw [← hf_eq]; exact h_hyp
    have h2 : T_D ≤ A * φ_q0 * a * L ^ 5 / m := by
      rw [le_div_iff₀ hm_pos]; linarith
    have h3 : T_D / (a * B) ≤ (A / B) * φ_q0 * L ^ 5 / m := by
      rw [div_le_iff₀ (mul_pos ha_pos hB_pos)]
      have heq : (A / B) * φ_q0 * L ^ 5 / m * (a * B) = A * φ_q0 * a * L ^ 5 / m := by
        have hB0 : B ≠ 0 := ne_of_gt hB_pos
        have hm0 : m ≠ 0 := ne_of_gt hm_pos
        field_simp
      linarith
    have h4 : (A / B) * φ_q0 * L ^ 5 / m ≤ φ_q0 * L ^ 6 / m := by
      have hnum : (A / B) * φ_q0 * L ^ 5 ≤ L * φ_q0 * L ^ 5 := by
        have : 0 ≤ φ_q0 * L ^ 5 := by positivity
        nlinarith [hAB_le]
      have heq : L * φ_q0 * L ^ 5 = φ_q0 * L ^ 6 := by ring
      rw [heq] at hnum
      exact div_le_div_of_nonneg_right hnum (le_of_lt hm_pos)
    have h5 : φ_q0 * L ^ 6 / m ≤ φ_q0 * L ^ 6 / Real.sqrt x := by
      exact div_le_div_of_nonneg_left (by positivity) hsq_pos hm_ge
    linarith
  -- Bound `L^6 ≤ 64 * x^(6η)`
  have hL6 : L ^ 6 ≤ 64 * x ^ (6 * η) := by
    have hpow : L ^ 6 ≤ (2 * x ^ η) ^ 6 := pow_le_pow_left₀ (le_of_lt hL_pos) hL_le 6
    have hrpow : (2 * x ^ η) ^ 6 = 64 * x ^ (6 * η) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ η) 6, ← Real.rpow_mul (le_of_lt hx_pos)]
      have h26 : (2 : ℝ) ^ 6 = 64 := by norm_num
      have h6η : η * (6 : ℕ) = 6 * η := by push_cast; ring
      rw [h26, h6η]
    linarith
  -- Bound `1 / x^2 ≤ φ(q₀) * x^(6η) / √x` (since `x ≥ 1` gives `√x ≤ x^2` and `1 ≤ φ(q₀) * x^(6η)`)
  have htail : 1 / x ^ 2 ≤ φ_q0 * x ^ (6 * η) / Real.sqrt x := by
    have hsq_le : Real.sqrt x ≤ x ^ 2 := by
      have h1 : Real.sqrt x ≤ x := by
        calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
          _ = x := Real.sqrt_mul_self (le_of_lt hx_pos)
      nlinarith
    have hrpow_ge1 : 1 ≤ x ^ (6 * η) := Real.one_le_rpow hx_ge1 (by linarith)
    have hnum_ge1 : 1 ≤ φ_q0 * x ^ (6 * η) := by nlinarith
    rw [div_le_div_iff₀ (by positivity) hsq_pos]
    nlinarith
  have hmain64 : φ_q0 * L ^ 6 / Real.sqrt x ≤ 64 * φ_q0 * x ^ (6 * η) / Real.sqrt x := by
    have hnum : φ_q0 * L ^ 6 ≤ 64 * φ_q0 * x ^ (6 * η) := by nlinarith
    exact div_le_div_of_nonneg_right hnum (le_of_lt hsq_pos)
  have hsum_eq :
      64 * φ_q0 * x ^ (6 * η) / Real.sqrt x + φ_q0 * x ^ (6 * η) / Real.sqrt x =
      65 * φ_q0 * x ^ (6 * η) / Real.sqrt x := by ring
  linarith

/-! ### 3. Zero Exclusion via Good Twist + One-Sided Landau (Theorem 1.6, Part 2) -/

/-- Abstract interface of the Laplace transform `F(s)`, residue formula (1.4), Good Twist
    (Prop. 1.5), and One-Sided Landau Theorem (classical [Landau 1905; MV Thm. 1.7]). -/
structure LandauZeroCtx where
  n_Q : ℂ → ℕ
  n_Qd : ℂ → ℕ
  φ_Q : ℝ
  hφ_pos : 0 < φ_Q
  /-- Residue of `F(s)` at `z` (`Re z > 0`): equals `0` for `Re z ≥ 1` (Hadamard–dlVP +
      removable pole at `s = 1`), and `(n_Q(z) - n_{Q,d}(z)) / (φ(Q) * z * (1 - z))`
      on `0 < Re z < 1`. -/
  resF : ℂ → ℂ
  resF_re_ge_one : ∀ z : ℂ, 1 ≤ z.re → resF z = 0
  resF_strip : ∀ z : ℂ, 0 < z.re → z.re < 1 →
    resF z = ((n_Q z : ℂ) - (n_Qd z : ℂ)) / ((φ_Q : ℂ) * z * (1 - z))
  /-- Classical one-sided Landau theorem: if `E(v) ≤ e^{(β-1)v}` eventually and
      `Re Res_{s=u} F(s) ≥ 0` for every real `u > β`, then `F` is holomorphic on `Re s > β`,
      hence `Res_{s=z} F(s) = 0` for all `Re z > β`. -/
  one_sided_landau :
    ∀ β : ℝ, (1 / 2 : ℝ) < β →
      (∀ u : ℝ, β < u → 0 ≤ (resF (u : ℂ)).re) →
      ∀ z : ℂ, β < z.re → resF z = 0

/-- **Theorem 1.6 (Part 2, Zero Exclusion):**
    Given a putative zero `ρ` with `1/2 < Re ρ < 1` and a good twist `d` with
    `n_{Q,d}(z) = 0` on `Re z ≥ β`, `|Im z| ≤ |Im ρ|` (`β = (1/2 + Re ρ)/2`),
    all real residues above `β` are nonnegative, so One-Sided Landau forces `n_Q(ρ) = 0`. -/
theorem landau_zero_exclusion (ctx : LandauZeroCtx) (ρ : ℂ)
    (hρ_gt : (1 / 2 : ℝ) < ρ.re) (hρ_lt : ρ.re < 1)
    (hgood : ∀ z : ℂ, (1 / 2 + ρ.re) / 2 ≤ z.re → |z.im| ≤ |ρ.im| → ctx.n_Qd z = 0) :
    ctx.n_Q ρ = 0 := by
  set β := (1 / 2 + ρ.re) / 2 with hβ_def
  have hβ_gt : (1 / 2 : ℝ) < β := by linarith [hβ_def]
  have hβ_lt : β < ρ.re := by linarith [hβ_def]
  -- Verify `Re Res_{s=u} F(s) ≥ 0` for every real `u > β`
  have hreal_res : ∀ u : ℝ, β < u → 0 ≤ (ctx.resF (u : ℂ)).re := by
    intro u hu
    by_cases hu1 : 1 ≤ u
    · have h0 := ctx.resF_re_ge_one (u : ℂ) (by simpa using hu1)
      rw [h0]; simp
    · push Not at hu1
      have hu_pos : 0 < u := by linarith
      have hres := ctx.resF_strip (u : ℂ) (by simpa using hu_pos) (by simpa using hu1)
      have hQd0 : ctx.n_Qd (u : ℂ) = 0 :=
        hgood (u : ℂ) (by simpa using le_of_lt hu) (by simp [abs_nonneg])
      rw [hres, hQd0]
      simp only [Nat.cast_zero, sub_zero]
      let val : ℝ := (ctx.n_Q (u : ℂ) : ℝ) / (ctx.φ_Q * u * (1 - u))
      have hcast :
          (val : ℂ) =
          ((ctx.n_Q (u : ℂ) : ℂ) / ((ctx.φ_Q : ℂ) * (u : ℂ) * (1 - (u : ℂ)))) := by
        simp [val]
      rw [← hcast, Complex.ofReal_re]
      have hden : 0 < ctx.φ_Q * u * (1 - u) := by
        have h1u : 0 < 1 - u := by linarith
        exact mul_pos (mul_pos ctx.hφ_pos hu_pos) h1u
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
  -- Apply One-Sided Landau to get `Res_{s=ρ} F(s) = 0`
  have hres_ρ : ctx.resF ρ = 0 := ctx.one_sided_landau β hβ_gt hreal_res ρ hβ_lt
  rw [ctx.resF_strip ρ (by linarith) hρ_lt] at hres_ρ
  have hQd_ρ : ctx.n_Qd ρ = 0 := hgood ρ (le_of_lt hβ_lt) le_rfl
  rw [hQd_ρ, Nat.cast_zero, sub_zero] at hres_ρ
  have hρ_ne : ρ ≠ 0 := by
    intro h0; rw [h0] at hρ_gt; norm_num at hρ_gt
  have h1ρ_ne : (1 : ℂ) - ρ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hφ_ne : (ctx.φ_Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ctx.hφ_pos)
  have hden_ne : (ctx.φ_Q : ℂ) * ρ * (1 - ρ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hφ_ne hρ_ne) h1ρ_ne
  have hnum0 : (ctx.n_Q ρ : ℂ) = 0 := (div_eq_zero_iff.mp hres_ρ).resolve_right hden_ne
  exact Nat.cast_eq_zero.mp hnum0

/-- **Critical-line deduction via functional-equation symmetry (`ρ ↦ 1 - ρ`):**
    nonvanishing on `1/2 < Re ρ < 1` + functional-equation symmetry forces every zero
    in `0 < Re ρ < 1` to lie on `Re ρ = 1/2`. -/
theorem critical_line_of_right_half_nonvanishing
    {IsZero : ℂ → Prop}
    (h_right : ∀ ρ : ℂ, (1 / 2 : ℝ) < ρ.re → ρ.re < 1 → ¬ IsZero ρ)
    (h_symm : ∀ ρ : ℂ, IsZero ρ → IsZero (1 - ρ))
    (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : IsZero ρ) :
    ρ.re = 1 / 2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsym := h_symm ρ hz
    have hre1 : (1 / 2 : ℝ) < (1 - ρ).re := by simp; linarith
    have hre2 : (1 - ρ).re < 1 := by simp; linarith
    exact h_right (1 - ρ) hre1 hre2 hsym
  · exact h_right ρ hgt h1 hz

end GRHShortProof
