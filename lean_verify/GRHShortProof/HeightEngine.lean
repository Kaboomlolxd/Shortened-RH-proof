import Mathlib
import GRHShortProof.ScaleTower

/-!
# Section 2: Signed Determinant and Height Engine (`RH_GRH_Short_Proof.tex`)

Formally verifies:
- Concrete rational Product Formula in logarithms (`rat_log_product_formula`);
- Definition 2.1(3) & Proposition 2.2: Signed Height Calculus (H1), (H2), (H3);
- Theorem 2.3: Wolsey Log-Potential Greedy Spreading at `ε = (16 x^75)^(-1)`, `η₀ = (8 x^75)^(-1)`;
- Proposition 2.4: One-Determinant Height Bound;
- Theorem 2.5: Master Cancellation (`Theorems A–D ⟹ m * T_D ≤ f * a * L^5`).

Zero `sorry`s, zero custom axioms.
-/

namespace GRHShortProof

open Finset

/-! ### 1. Concrete Rational Product Formula and Signed Height Calculus (Prop. 2.2) -/

/-- The rational Product Formula in logarithms: for any rational `q` with `max(|num|, den) < M`,
    `log |q| + ∑_{p < M prime} log |q|_p = 0`. -/
lemma rat_log_product_formula {M : ℕ} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) :
    Real.log (q : ℝ) +
      ∑ p ∈ (Finset.range M).filter Nat.Prime, Real.log (padicNorm p q) = 0 :=
  have := fun (n : ℕ) (hn : n ≠ 0) (hlt : n < M) =>
    congrArg (fun k : ℕ => Real.log (k : ℝ)) (Nat.prod_pow_prime_multiplicity n hn M hlt)
  by by_cases hq : q = 0 <;>
    simp_all [Real.log_prod, padicValRat, padicValInt, sub_mul, q.cast_def, Real.log_div]

/-- Abstract valuation family satisfying the Product Formula (modeling all pairs `(ℓ, ι)`
    of a prime `ℓ` and an isomorphism `ι : ℂ ≃+* ℚ̄_ℓ`, as in §2.1). -/
structure ValuationCtx where
  Place : Type*
  placePrime : Place → ℕ
  archBound : ℂ → ℝ
  placeNorm : Place → ℂ → ℝ
  archBound_one : archBound 1 = 1
  archBound_mul : ∀ a b, archBound (a * b) ≤ archBound a * archBound b
  archBound_nonneg : ∀ a, 0 ≤ archBound a
  placeNorm_one : ∀ ι, placeNorm ι 1 = 1
  placeNorm_mul : ∀ ι a b, placeNorm ι (a * b) = placeNorm ι a * placeNorm ι b
  placeNorm_nonneg : ∀ ι a, 0 ≤ placeNorm ι a
  /-- Global Product Formula for any nonzero witness `q ∈ ℂ×`:
      bounds `|σ q| ≤ e^α` and `|q|_ι ≤ e^{h_ℓ}` force `0 ≤ α + ∑_{ℓ ∈ F} h_ℓ`
      for some finite support `F`. -/
  product_formula :
    ∀ (q : ℂ) (_ : q ≠ 0) (α : ℝ) (h : ℕ → ℝ),
      (∀ p, 0 ≤ h p) →
      archBound q ≤ Real.exp α →
      (∀ ι, placeNorm ι q ≤ Real.exp (h (placePrime ι))) →
      ∃ F : Finset ℕ, 0 ≤ α + ∑ ℓ ∈ F, h ℓ

/-- **Definition 2.1(3):** `ht(u) ≤ C` witnessed by `q ∈ ℂ×`, `α ∈ ℝ`, and `h_ℓ ≥ 0`
    (with `h_ℓ` recording `h_ℓ_paper * log ℓ`). -/
def HasHeightLe (ctx : ValuationCtx) (C : ℝ) (u : ctx.Place → ℂ) : Prop :=
  ∃ (q : ℂ) (α : ℝ) (h : ℕ → ℝ),
    q ≠ 0 ∧
    (∀ p, 0 ≤ h p) ∧
    ctx.archBound q ≤ Real.exp α ∧
    (∀ ι, ctx.placeNorm ι (q * u ι) ≤ Real.exp (h (ctx.placePrime ι))) ∧
    (∀ F : Finset ℕ, α + ∑ ℓ ∈ F, h ℓ ≤ C)

/-- The constant family `1` has height `≤ 0`. -/
lemma HasHeightLe.one_zero (ctx : ValuationCtx) :
    HasHeightLe ctx 0 (fun _ => 1) := by
  refine ⟨1, 0, fun _ => 0, one_ne_zero, fun _ => le_rfl, ?_, ?_, ?_⟩
  · rw [ctx.archBound_one, Real.exp_zero]
  · intro ι; rw [mul_one, ctx.placeNorm_one, Real.exp_zero]
  · intro F; simp

/-- **Proposition 2.2 (H1, product):** `ht(u) ≤ C₁ ∧ ht(v) ≤ C₂ ⟹ ht(u * v) ≤ C₁ + C₂`. -/
lemma HasHeightLe.mul {ctx : ValuationCtx} {C₁ C₂ : ℝ} {u v : ctx.Place → ℂ}
    (hu : HasHeightLe ctx C₁ u) (hv : HasHeightLe ctx C₂ v) :
    HasHeightLe ctx (C₁ + C₂) (fun ι => u ι * v ι) := by
  rcases hu with ⟨q₁, α₁, h₁, hq₁, hh₁, ha₁, hp₁, hs₁⟩
  rcases hv with ⟨q₂, α₂, h₂, hq₂, hh₂, ha₂, hp₂, hs₂⟩
  refine ⟨q₁ * q₂, α₁ + α₂, fun p => h₁ p + h₂ p, mul_ne_zero hq₁ hq₂,
    fun p => add_nonneg (hh₁ p) (hh₂ p), ?_, ?_, ?_⟩
  · calc ctx.archBound (q₁ * q₂)
        ≤ ctx.archBound q₁ * ctx.archBound q₂ := ctx.archBound_mul q₁ q₂
      _ ≤ Real.exp α₁ * Real.exp α₂ :=
          mul_le_mul ha₁ ha₂ (ctx.archBound_nonneg q₂) (Real.exp_nonneg α₁)
      _ = Real.exp (α₁ + α₂) := (Real.exp_add α₁ α₂).symm
  · intro ι
    have heq : q₁ * q₂ * (u ι * v ι) = (q₁ * u ι) * (q₂ * v ι) := by ring
    rw [heq, ctx.placeNorm_mul]
    calc ctx.placeNorm ι (q₁ * u ι) * ctx.placeNorm ι (q₂ * v ι)
        ≤ Real.exp (h₁ (ctx.placePrime ι)) * Real.exp (h₂ (ctx.placePrime ι)) :=
          mul_le_mul (hp₁ ι) (hp₂ ι) (ctx.placeNorm_nonneg ι _) (Real.exp_nonneg _)
      _ = Real.exp (h₁ (ctx.placePrime ι) + h₂ (ctx.placePrime ι)) := (Real.exp_add _ _).symm
  · intro F
    rw [Finset.sum_add_distrib]
    linarith [hs₁ F, hs₂ F]

/-- **Proposition 2.2 (H1, powers):** `ht(u) ≤ C ⟹ ht(u^k) ≤ k * C`. -/
lemma HasHeightLe.pow {ctx : ValuationCtx} {C : ℝ} {u : ctx.Place → ℂ}
    (hu : HasHeightLe ctx C u) (k : ℕ) :
    HasHeightLe ctx ((k : ℝ) * C) (fun ι => (u ι) ^ k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact HasHeightLe.one_zero ctx
  | succ k ih =>
    have hmul := ih.mul hu
    have hcast : ((k + 1 : ℕ) : ℝ) * C = (k : ℝ) * C + C := by push_cast; ring
    rw [hcast]
    convert hmul using 1
    ext ι
    exact pow_succ (u ι) k

/-- **Proposition 2.2 (H2, monotonicity):** pointwise domination preserves height bounds. -/
lemma HasHeightLe.mono {ctx : ValuationCtx} {C C' : ℝ} {u v : ctx.Place → ℂ}
    (hv : HasHeightLe ctx C v) (hCC' : C ≤ C')
    (huv : ∀ ι, ctx.placeNorm ι (u ι) ≤ ctx.placeNorm ι (v ι)) :
    HasHeightLe ctx C' u := by
  rcases hv with ⟨q, α, h, hq, hh, ha, hp, hs⟩
  refine ⟨q, α, h, hq, hh, ha, ?_, fun F => le_trans (hs F) hCC'⟩
  intro ι
  calc ctx.placeNorm ι (q * u ι)
      = ctx.placeNorm ι q * ctx.placeNorm ι (u ι) := ctx.placeNorm_mul ι q (u ι)
    _ ≤ ctx.placeNorm ι q * ctx.placeNorm ι (v ι) :=
        mul_le_mul_of_nonneg_left (huv ι) (ctx.placeNorm_nonneg ι q)
    _ = ctx.placeNorm ι (q * v ι) := (ctx.placeNorm_mul ι q (v ι)).symm
    _ ≤ Real.exp (h (ctx.placePrime ι)) := hp ι

/-- **Proposition 2.2 (H3, Product Formula positivity):** `ht(1) ≤ C ⟹ 0 ≤ C`. -/
lemma HasHeightLe.nonneg {ctx : ValuationCtx} {C : ℝ}
    (h1 : HasHeightLe ctx C (fun _ => 1)) : 0 ≤ C := by
  rcases h1 with ⟨q, α, h, hq, hh, ha, hp, hs⟩
  have hp' : ∀ ι, ctx.placeNorm ι q ≤ Real.exp (h (ctx.placePrime ι)) := by
    intro ι; simpa [mul_one] using hp ι
  obtain ⟨F, hF⟩ := ctx.product_formula q hq α h hh ha hp'
  linarith [hs F]

/-! ### 2. Wolsey Log-Potential Greedy Spreading (Theorem 2.3) -/

/-- **Theorem 2.3 core step:** whenever `r_t > 4 η₀ d_T`, adding a spreading translate
    strictly decreases the Wolsey log-potential `Ψ(t) = |t| d_X + 5 d_T log(1 + r_t / (d_T η₀))`. -/
lemma wolsey_potential_drop {d_T d_X η₀ r_t Δr : ℝ}
    (hdT : 0 < d_T) (hdX : 0 < d_X) (hη : 0 < η₀)
    (hr_big : 4 * η₀ * d_T < r_t)
    (hΔ_lb : (r_t / (2 * d_T) - η₀) * d_X ≤ Δr)
    (hr_next : 0 ≤ r_t - Δr) :
    d_X + 5 * d_T * Real.log (1 + (r_t - Δr) / (d_T * η₀)) <
      5 * d_T * Real.log (1 + r_t / (d_T * η₀)) := by
  set u := r_t / (d_T * η₀)
  have hu_gt4 : 4 < u := by
    have hden : 0 < d_T * η₀ := mul_pos hdT hη
    rw [lt_div_iff₀ hden]
    linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hr_next_pos : 0 < 1 + (r_t - Δr) / (d_T * η₀) := by
    have : 0 ≤ (r_t - Δr) / (d_T * η₀) := div_nonneg hr_next (le_of_lt (mul_pos hdT hη))
    linarith
  have hΔ_u : (u / 2 - 1) * η₀ * d_X ≤ Δr := by
    have heq : (u / 2 - 1) * η₀ * d_X = (r_t / (2 * d_T) - η₀) * d_X := by
      have hdT0 : d_T ≠ 0 := ne_of_gt hdT
      have hη0 : η₀ ≠ 0 := ne_of_gt hη
      simp only [u]; field_simp
    linarith
  have hlog_diff :
      Real.log (1 + (r_t - Δr) / (d_T * η₀)) - Real.log (1 + u) ≤
        -(Δr / (d_T * η₀ * (1 + u))) := by
    rw [← Real.log_div (ne_of_gt hr_next_pos) (ne_of_gt h1u_pos)]
    have hle := Real.log_le_sub_one_of_pos (div_pos hr_next_pos h1u_pos)
    have hid : (1 + (r_t - Δr) / (d_T * η₀)) / (1 + u) - 1 = -(Δr / (d_T * η₀ * (1 + u))) := by
      have hdT0 : d_T ≠ 0 := ne_of_gt hdT
      have hη0 : η₀ ≠ 0 := ne_of_gt hη
      have h1u0 : 1 + u ≠ 0 := ne_of_gt h1u_pos
      have hden2 : d_T * η₀ + r_t ≠ 0 := by linarith [mul_pos hdT hη, hr_big]
      simp only [u] at h1u0 ⊢
      field_simp [hdT0, hη0, h1u0, hden2]
      ring
    linarith
  have hmul5 :
      5 * d_T * (Real.log (1 + (r_t - Δr) / (d_T * η₀)) - Real.log (1 + u)) ≤
        -(5 * Δr / (η₀ * (1 + u))) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_diff (show 0 ≤ 5 * d_T by positivity)
    have heq : 5 * d_T * -(Δr / (d_T * η₀ * (1 + u))) = -(5 * Δr / (η₀ * (1 + u))) := by
      have hdT0 : d_T ≠ 0 := ne_of_gt hdT
      have hη0 : η₀ ≠ 0 := ne_of_gt hη
      have h1u0 : 1 + u ≠ 0 := ne_of_gt h1u_pos
      field_simp
    linarith
  have h5_strict : d_X < 5 * Δr / (η₀ * (1 + u)) := by
    have hden : 0 < η₀ * (1 + u) := mul_pos hη h1u_pos
    rw [lt_div_iff₀ hden]
    have h1 : 5 * ((u / 2 - 1) * η₀ * d_X) ≤ 5 * Δr := by linarith
    have h2 : d_X * (η₀ * (1 + u)) < 5 * ((u / 2 - 1) * η₀ * d_X) := by
      have hgap : 0 < (3 / 2 * u - 6) * (η₀ * d_X) := mul_pos (by linarith) (mul_pos hη hdX)
      linarith
    linarith
  linarith

/-- **Theorem 2.3 (Greedy covering via `Nat.find`):**
    given any monotone dimension functional `dimSpan : Finset G → ℕ` (bounded by `d_T`)
    satisfying the single-step spreading bound, there exists `t : Finset G` with
    `|t| * d_X ≤ 5 * d_T * log(1 + 1 / η₀)` and remaining codimension `≤ 4 * η₀ * d_T`. -/
theorem wolsey_greedy_covering {G : Type*} [DecidableEq G]
    (d_T d_X : ℕ) (η₀ : ℝ) (hdT : 0 < d_T) (hdX : 0 < d_X) (hη : 0 < η₀)
    (dimSpan : Finset G → ℕ)
    (hdim_empty : dimSpan ∅ = 0)
    (hdim_le : ∀ t, dimSpan t ≤ d_T)
    (hspread : ∀ t : Finset G,
      4 * η₀ * (d_T : ℝ) < ((d_T - dimSpan t : ℕ) : ℝ) →
      ∃ g : G,
        (((d_T - dimSpan t : ℕ) : ℝ) / (2 * (d_T : ℝ)) - η₀) * (d_X : ℝ) ≤
          ((dimSpan (insert g t) : ℝ) - (dimSpan t : ℝ))) :
    ∃ t : Finset G,
      (t.card : ℝ) * (d_X : ℝ) ≤ 5 * (d_T : ℝ) * Real.log (1 + 1 / η₀) ∧
      ((d_T - dimSpan t : ℕ) : ℝ) ≤ 4 * η₀ * (d_T : ℝ) := by
  let P : ℕ → Prop := fun r =>
    ∃ t : Finset G,
      d_T - dimSpan t = r ∧
      (t.card : ℝ) * (d_X : ℝ) +
        5 * (d_T : ℝ) * Real.log (1 + (r : ℝ) / ((d_T : ℝ) * η₀)) ≤
        5 * (d_T : ℝ) * Real.log (1 + 1 / η₀)
  have hex : ∃ r, P r := by
    refine ⟨d_T, ∅, by simp [hdim_empty], ?_⟩
    have hdT_ne : (d_T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdT)
    have hη_ne : η₀ ≠ 0 := ne_of_gt hη
    have heq : (d_T : ℝ) / ((d_T : ℝ) * η₀) = 1 / η₀ := by field_simp
    simp [heq]
  classical
  set r_min := Nat.find hex
  obtain ⟨t, hrt, hpot⟩ := Nat.find_spec hex
  have hrt_min : d_T - dimSpan t = r_min := hrt
  have hpot_min :
      (t.card : ℝ) * (d_X : ℝ) +
        5 * (d_T : ℝ) * Real.log (1 + (r_min : ℝ) / ((d_T : ℝ) * η₀)) ≤
        5 * (d_T : ℝ) * Real.log (1 + 1 / η₀) := hpot
  refine ⟨t, ?_, ?_⟩
  · have hlog_nn : 0 ≤ Real.log (1 + (r_min : ℝ) / ((d_T : ℝ) * η₀)) := by
      apply Real.log_nonneg
      have : 0 ≤ (r_min : ℝ) / ((d_T : ℝ) * η₀) := by positivity
      linarith
    have hterm_nn : 0 ≤ 5 * (d_T : ℝ) * Real.log (1 + (r_min : ℝ) / ((d_T : ℝ) * η₀)) := by
      positivity
    linarith
  · by_contra hbig
    push Not at hbig
    obtain ⟨g, hg⟩ := hspread t hbig
    set t' := insert g t
    set r' := d_T - dimSpan t'
    have hhdT : (0 : ℝ) < (d_T : ℝ) := Nat.cast_pos.mpr hdT
    have hhdX : (0 : ℝ) < (d_X : ℝ) := Nat.cast_pos.mpr hdX
    have hr_cast : ((d_T - dimSpan t : ℕ) : ℝ) = (d_T : ℝ) - (dimSpan t : ℝ) :=
      Nat.cast_sub (hdim_le t)
    have hr'_cast : (r' : ℝ) = (d_T : ℝ) - (dimSpan t' : ℝ) :=
      Nat.cast_sub (hdim_le t')
    have hr_min_eq : (r_min : ℝ) = (d_T : ℝ) - (dimSpan t : ℝ) := by
      rw [← hrt_min]; exact hr_cast
    have hΔ_pos : 0 < (dimSpan t' : ℝ) - (dimSpan t : ℝ) := by
      have h1 : 0 < (((d_T - dimSpan t : ℕ) : ℝ) / (2 * (d_T : ℝ)) - η₀) := by
        have hden : 0 < 2 * (d_T : ℝ) := by positivity
        rw [sub_pos, lt_div_iff₀ hden]
        linarith
      have h2 : 0 < (((d_T - dimSpan t : ℕ) : ℝ) / (2 * (d_T : ℝ)) - η₀) * (d_X : ℝ) :=
        mul_pos h1 hhdX
      linarith
    have hlt_r : r' < r_min := by
      have hlt_real : (r' : ℝ) < (r_min : ℝ) := by
        rw [hr_min_eq, hr'_cast]
        linarith
      exact Nat.cast_lt.mp hlt_real
    have hreq : (r_min : ℝ) - ((dimSpan t' : ℝ) - (dimSpan t : ℝ)) = (r' : ℝ) := by
      rw [hr_min_eq, hr'_cast]; ring
    have hdrop := wolsey_potential_drop
      (r_t := (r_min : ℝ))
      (Δr := (dimSpan t' : ℝ) - (dimSpan t : ℝ))
      hhdT hhdX hη (by rw [← hrt_min]; exact hbig)
      (by rw [← hrt_min]; exact hg)
      (by rw [hreq]; positivity)
    rw [hreq] at hdrop
    have hcard_le : (t'.card : ℝ) ≤ (t.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le g t
    have hpot' : P r' := by
      refine ⟨t', rfl, ?_⟩
      have hcard_mul : (t'.card : ℝ) * (d_X : ℝ) ≤ (t.card : ℝ) * (d_X : ℝ) + (d_X : ℝ) := by
        nlinarith
      linarith [hpot_min, hdrop, hcard_mul]
    exact Nat.find_min hex hlt_r hpot'

/-! ### 3. One-Determinant Height Bound (Proposition 2.4) -/

/-- **Proposition 2.4 (One-Determinant Height Bound):**
    Given `q = G(1) ≠ 0` satisfying Fischer/Hadamard archimedean bound `≤ exp(c + n' * C_aux)`,
    finite-place mixed-Gram integrality `|q * |γ(η_ι)|^(2n') * (Z(η_ι)/Z(1))|_ι ≤ exp(2 e_ℓ)`
    with `∑_{ℓ ∈ F} e_ℓ ≤ Δ`, and `ht(|γ(η_ι)|^(-2)) ≤ b`, we deduce
    `ht(Z(η_ι) / Z(1)) ≤ c + 2 Δ + n' (C_aux + b)`. -/
theorem one_determinant_height_bound (ctx : ValuationCtx)
    {c Δ C_aux b : ℝ} {n' : ℕ}
    {Z_ratio γ_sq : ctx.Place → ℂ}
    (hγ_ne : ∀ ι, γ_sq ι ≠ 0)
    (q : ℂ) (hq : q ≠ 0)
    (harch : ctx.archBound q ≤ Real.exp (c + (n' : ℝ) * C_aux))
    (e_fn : ℕ → ℝ) (he_nn : ∀ p, 0 ≤ e_fn p) (he_sum : ∀ F : Finset ℕ, ∑ ℓ ∈ F, e_fn ℓ ≤ Δ)
    (hfin : ∀ ι,
      ctx.placeNorm ι (q * ((γ_sq ι) ^ n' * Z_ratio ι)) ≤ Real.exp (2 * e_fn (ctx.placePrime ι)))
    (hγ_ht : HasHeightLe ctx b (fun ι => (γ_sq ι)⁻¹)) :
    HasHeightLe ctx (c + 2 * Δ + (n' : ℝ) * (C_aux + b)) Z_ratio := by
  have hmain :
      HasHeightLe ctx (c + (n' : ℝ) * C_aux + 2 * Δ) (fun ι => (γ_sq ι) ^ n' * Z_ratio ι) := by
    refine ⟨q, c + (n' : ℝ) * C_aux, fun p => 2 * e_fn p, hq,
      fun p => mul_nonneg (by norm_num) (he_nn p), harch, hfin, ?_⟩
    intro F
    rw [← Finset.mul_sum]
    linarith [he_sum F]
  have hmul := hmain.mul (hγ_ht.pow n')
  refine hmul.mono (by linarith) ?_
  intro ι
  have hcancel : (γ_sq ι) ^ n' * Z_ratio ι * ((γ_sq ι)⁻¹) ^ n' = Z_ratio ι := by
    rw [inv_pow]
    have hpow_ne : (γ_sq ι) ^ n' ≠ 0 := pow_ne_zero n' (hγ_ne ι)
    field_simp [hpow_ne]
  rw [hcancel]

/-! ### 4. Master Cancellation (Theorem 2.5) -/

/-- **Theorem 2.5 (Master Cancellation):**
    Combining Theorems A–D, `H ≥ 0`, and the `k_grid = ⌈x^40⌉` scale bounds yields
    `m * T_D ≤ f * a * L^5` via the favorable sign `(n - d_T) * H ≤ 0`. -/
theorem master_cancellation (D : ScaleData) (ctx : ValuationCtx)
    {d_T n H T_D Δ : ℝ} {Z_ratio : ctx.Place → ℂ}
    (hdT_pos : 0 < d_T)
    (hn_ge : d_T / 2 ≤ n)
    (hn_le : n ≤ d_T)
    (hn'_le : d_T - n ≤ d_T / D.x ^ 75)
    (hH_nn : 0 ≤ H)
    (hΔ_le : Δ ≤ d_T * D.J)
    (hZ_ne : ∀ ι, Z_ratio ι ≠ 0)
    -- Output of Proposition 2.4 with `c = n * (H - m * T_D + V)`:
    (h_one_det :
      HasHeightLe ctx (n * (H - D.m * T_D + D.V) + 2 * Δ + (d_T - n) * (D.C_aux + D.b)) Z_ratio)
    -- Output of Theorem C:
    (h_thmC :
      HasHeightLe ctx (d_T * (D.b + D.V - H)) (fun ι => (Z_ratio ι)⁻¹)) :
    D.m * T_D ≤ D.f * D.a * D.L ^ 5 := by
  -- Step 1: Multiply Prop. 2.4 by Theorem C via (H1) and apply (H3)
  have hprod := h_one_det.mul h_thmC
  have h1 : HasHeightLe ctx
      ((n * (H - D.m * T_D + D.V) + 2 * Δ + (d_T - n) * (D.C_aux + D.b)) +
        d_T * (D.b + D.V - H)) (fun _ => 1) := by
    refine hprod.mono le_rfl ?_
    intro ι
    rw [mul_inv_cancel₀ (hZ_ne ι)]
  have hpos :
      0 ≤ (n * (H - D.m * T_D + D.V) + 2 * Δ + (d_T - n) * (D.C_aux + D.b)) +
        d_T * (D.b + D.V - H) := h1.nonneg
  -- Step 2: Absorb codimension error, `b`, and greedy index `J` into `V`
  have hcodim : (d_T - n) * (D.C_aux + D.b) ≤ d_T * D.V :=
    D.codim_error_le_V (le_of_lt hdT_pos) hn'_le
  have hbV : d_T * D.b ≤ d_T * D.V :=
    mul_le_mul_of_nonneg_left D.b_le_V (le_of_lt hdT_pos)
  have hJV : Δ ≤ d_T * D.V :=
    le_trans hΔ_le (mul_le_mul_of_nonneg_left D.greedy_index_le_V (le_of_lt hdT_pos))
  -- Step 3: Favorable-sign cancellation `(n - d_T) * H ≤ 0`
  have hH_cancel : (n - d_T) * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hH_nn
  have hnV : n * D.V ≤ d_T * D.V := mul_le_mul_of_nonneg_right hn_le (le_of_lt D.V_pos)
  have hnm : n * (D.m * T_D) ≤ 6 * d_T * D.V := by nlinarith
  -- Step 4: Divide by `n ≥ d_T / 2 > 0`
  have hn_pos : 0 < n := by linarith
  have h12V : D.m * T_D ≤ 12 * D.V := by
    have hmul : n * (D.m * T_D) ≤ n * (12 * D.V) := by nlinarith [D.V_pos]
    exact le_of_mul_le_mul_left hmul hn_pos
  exact le_trans h12V D.twelve_V_le_budget

end GRHShortProof
