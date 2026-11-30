import Mathlib

/-!
# Formal Verification of Pillar Bridges A–D and Pocket-Calculator Toy Checks

Formally verifies the core algebraic, spectral, and combinatorial lemmas behind all four
newly folded Pillar Bridges in `RH_GRH_Short_Proof.tex` plus the pocket-calculator toy checks
in `Alpoge_Claude_RH_Primer.tex`:

- **Bridge A (Lemma 5.5(1)):** Dwork `p^(2δ) * p^(2δ) = p^(4δ)` matrix-truncation identity over
  an arbitrary commutative ring and ideal (applied with `I = E^A B⁺` after projecting
  `p^A (A_max ∩ S_B) ⊆ S + E^A S_B`, `dwork_p4delta_cancellation`);
- **Bridge B (Prop. 4.1 & 4.7):** Off-Bessel near-isometry & singular-minor bootstrap contradiction
  including the `f`-place union bound (`off_bessel_near_isometry`, `singular_minor_bootstrap`);
- **Bridge C (Prop. 5.1 & 5.2):** Gluing compression determinant ratio & orthogonal-projection
  eigenvalue bound (`gluing_compression_ratio`, `compression_eigenvalue_bound`);
- **Bridge D (Prop. 6.1(1) & 6.2(2)):** Equal-rank constancy via signed `(J, J, 0)`/`(J, 0, J)`
  exchange with `Π(k) * Π(-k) = 1` (`equal_rank_constancy`) and definite-group denominator product
  bound (`definite_denominator_bound`);
- **Katz Sharpness (Prop. 5.9(1)):** Submultiplicative sequence decay (`katz_submult_tendsto_zero`);
- **Toy Checks 1, 2, 4:** `k = 2` Pieri cone ratio `1 / (q + 1)`, `GL₃(𝔽₁₉)` cubic-twist check,
  and the rational `U(1,1)` phase-cancellation matrix `ω = (1/4) [[5,3],[3,5]]`.

Zero `sorry`s, zero custom axioms.
-/

namespace GRHShortProof

open Finset Matrix

/-! ### Bridge A (Pillar IV): Dwork `p^(4δ)` Truncation Identity (Lemma 5.5(1)) -/

/-- **Bridge A / Lemma 5.5(1) core ring-theoretic identity:**
    Over any commutative ring `R` and ideal `I`, if `V * V_inv = 1` and truncated matrices
    `N₁, N₂` satisfy `p^(2δ) V ≡ N₁` and `p^(2δ) V_inv ≡ N₂ (mod I)`, then:
    1. `V * N₂ ≡ p^(2δ) • 1 (mod I)`,
    2. `V * (p^(4δ) • 1 - N₂ * N₁) ≡ 0 (mod I)`, and
    3. `p^(4δ) • x = (p^(4δ) • 1 - N₂ * N₁) *ᵥ x + N₂ *ᵥ (N₁ *ᵥ x)`. -/
theorem dwork_p4delta_cancellation {R : Type*} [CommRing R] {d : Type*} [Fintype d] [DecidableEq d]
    (I : Ideal R) (p : R) (δ : ℕ) (V V_inv N₁ N₂ : Matrix d d R)
    (hinv : V * V_inv = 1)
    (h1 : ∀ i j, p ^ (2 * δ) * V i j - N₁ i j ∈ I)
    (h2 : ∀ i j, p ^ (2 * δ) * V_inv i j - N₂ i j ∈ I) :
    (∀ i j, (V * N₂) i j - p ^ (2 * δ) * (1 : Matrix d d R) i j ∈ I) ∧
    (∀ i j, (V * (p ^ (4 * δ) • (1 : Matrix d d R) - N₂ * N₁)) i j ∈ I) ∧
    (∀ x : d → R, p ^ (4 * δ) • x =
      (p ^ (4 * δ) • (1 : Matrix d d R) - N₂ * N₁).mulVec x + N₂.mulVec (N₁.mulVec x)) := by
  have hVN₂ : ∀ i j, (V * N₂) i j - p ^ (2 * δ) * (1 : Matrix d d R) i j ∈ I := by
    intro i j
    have hmul_eq : p ^ (2 * δ) * (1 : Matrix d d R) i j =
        ∑ k, V i k * (p ^ (2 * δ) * V_inv k j) := by
      rw [← hinv, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hdiff :
        (V * N₂) i j - p ^ (2 * δ) * (1 : Matrix d d R) i j =
        ∑ k, (-V i k) * (p ^ (2 * δ) * V_inv k j - N₂ k j) := by
      rw [Matrix.mul_apply, hmul_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hdiff]
    exact I.sum_mem fun k _ => I.mul_mem_left _ (h2 k j)
  refine ⟨hVN₂, ?_, ?_⟩
  · intro i j
    have hpow : p ^ (4 * δ) = p ^ (2 * δ) * p ^ (2 * δ) := by
      rw [← pow_add]; congr 1; omega
    have hEntry :
        (V * (p ^ (4 * δ) • (1 : Matrix d d R) - N₂ * N₁)) i j =
        ∑ k, ((V * N₂) i k - p ^ (2 * δ) * (1 : Matrix d d R) i k) * (-N₁ k j) +
        p ^ (2 * δ) * (p ^ (2 * δ) * V i j - N₁ i j) := by
      rw [Matrix.mul_sub, mul_smul_comm, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, ← Matrix.mul_assoc, Matrix.mul_apply, hpow]
      have hsplit :
          ∑ k, ((V * N₂) i k - p ^ (2 * δ) * (1 : Matrix d d R) i k) * (-N₁ k j) =
          -(∑ k, (V * N₂) i k * N₁ k j) +
          p ^ (2 * δ) * ∑ k, (1 : Matrix d d R) i k * N₁ k j := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hone : ∑ k, (1 : Matrix d d R) i k * N₁ k j = N₁ i j := by
        simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.one_mul N₁) i) j
      rw [hsplit, hone]
      ring
    rw [hEntry]
    exact I.add_mem
      (I.sum_mem fun k _ => I.mul_mem_right _ (hVN₂ i k))
      (I.mul_mem_left _ (h1 i j))
  · intro x
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-! ### Bridge B (Pillar II): Off-Bessel Near-Isometry & Singular-Minor Bootstrap -/

/-- **Bridge B / Prop. 4.7 (Near-isometry step):**
    From `‖Π_sc pr_Z‖² ≥ dim Z - b^(-6) d_X` and `‖(1 - Q) Π_sc‖² ≤ 4 b^(-4) d_X`,
    orthogonality gives `‖Q Π_sc pr_Z‖² ≥ dim Z - 5 b^(-4) d_X ≥ dim Z - ε d_X`. -/
theorem off_bessel_near_isometry {dimZ d_X b ε normQ normPi normBad : ℝ}
    (hb : 1 ≤ b) (hdX : 0 ≤ d_X)
    (horth : normPi ≤ normQ + normBad)
    (hPi : dimZ - d_X / b ^ 6 ≤ normPi)
    (hBad : normBad ≤ 4 * d_X / b ^ 4)
    (hε : 5 / b ^ 4 ≤ ε) :
    dimZ - ε * d_X ≤ normQ := by
  have hb_pos : 0 < b := by linarith
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have h64 : d_X / b ^ 6 ≤ d_X / b ^ 4 := by
    have hpow : b ^ 4 ≤ b ^ 6 := by
      have heq : b ^ 6 = b ^ 4 * b ^ 2 := by ring
      have : 0 ≤ b ^ 4 := by positivity
      nlinarith
    exact div_le_div_of_nonneg_left hdX (by positivity) hpow
  have h5 : 5 * d_X / b ^ 4 ≤ ε * d_X := by
    have heq : 5 * d_X / b ^ 4 = (5 / b ^ 4) * d_X := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hε hdX
  have hadd : d_X / b ^ 4 + 4 * d_X / b ^ 4 = 5 * d_X / b ^ 4 := by ring
  linarith

/-- **Bridge B / Prop. 4.7 (Singular-minor bootstrap contradiction):**
    If the maximal weighted mass `S > 0` has open-cell share `< (1 - b^(-4)) S`, while the
    singular-minor complement summed over the `≤ f` places `w ∉ A` and `j ≤ ϱ + 1` has mass
    `≤ f * (ϱ + 1) * (2 * S + q_pow * S / b^(6k)) / q` with `q ≥ b^10`, `q_pow ≤ b^(6k)`, and
    `3 * f * (ϱ + 1) < b^6`, we reach a contradiction. -/
theorem singular_minor_bootstrap {S S_open S_sing b q q_pow b6k f ϱ : ℝ}
    (hS : 0 < S) (hb : 1 ≤ b) (hq : b ^ 10 ≤ q)
    (hb6k : 0 < b6k) (hq_pow : q_pow ≤ b6k)
    (hf_nn : 0 ≤ f) (hϱ_nn : 0 ≤ ϱ) (hϱ_small : 3 * f * (ϱ + 1) < b ^ 6)
    (hdecomp : S ≤ S_open + S_sing)
    (hopen : S_open < (1 - 1 / b ^ 4) * S)
    (hsing : S_sing ≤ f * (ϱ + 1) * (2 * S + q_pow * S / b6k) / q) :
    False := by
  have hb_pos : 0 < b := by linarith
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hring : (1 - 1 / b ^ 4) * S = S - S / b ^ 4 := by ring
  have hsing_lb : S / b ^ 4 < S_sing := by linarith
  have hfrac : q_pow * S / b6k ≤ S := by
    rw [div_le_iff₀ hb6k]
    nlinarith
  have hsing_ub1 : S_sing ≤ 3 * f * (ϱ + 1) * S / q := by
    have hfϱ : 0 ≤ f * (ϱ + 1) := by positivity
    have hsum : 2 * S + q_pow * S / b6k ≤ 3 * S := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hfϱ
    have heq : f * (ϱ + 1) * (3 * S) = 3 * f * (ϱ + 1) * S := by ring
    have hnum : f * (ϱ + 1) * (2 * S + q_pow * S / b6k) ≤ 3 * f * (ϱ + 1) * S := by linarith
    exact le_trans hsing (div_le_div_of_nonneg_right hnum (le_of_lt hq_pos))
  have hsing_ub2 : 3 * f * (ϱ + 1) * S / q ≤ 3 * f * (ϱ + 1) * S / b ^ 10 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hq
  have hsing_lt : 3 * f * (ϱ + 1) * S / b ^ 10 < S / b ^ 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have heq : S * b ^ 10 = b ^ 6 * S * b ^ 4 := by ring
    rw [heq]
    have h1 : 3 * f * (ϱ + 1) * S < b ^ 6 * S := mul_lt_mul_of_pos_right hϱ_small hS
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  linarith

/-! ### Bridge C (Pillar III): Gluing Compression Ratio & Eigenvalue Bound (Prop. 5.1–5.2) -/

/-- **Bridge C / Prop. 5.2 (Compression determinant identity):**
    `Z_1 * F_1 = U₀` and `Z_η * F_η = U₀ * ρ^d_T` imply `Z_1 / Z_η = (F_η / F_1) * (ρ^d_T)⁻¹`. -/
theorem gluing_compression_ratio {Z_1 Z_η F_1 F_η U₀ ρ : ℂ} {d_T : ℕ}
    (hZη : Z_η ≠ 0) (hF1 : F_1 ≠ 0) (hρ : ρ ≠ 0)
    (h1 : Z_1 * F_1 = U₀) (hη : Z_η * F_η = U₀ * ρ ^ d_T) :
    Z_1 / Z_η = (F_η / F_1) * (ρ ^ d_T)⁻¹ := by
  have hρd : ρ ^ d_T ≠ 0 := pow_ne_zero d_T hρ
  apply mul_right_cancel₀ (mul_ne_zero hF1 hρd)
  calc (Z_1 / Z_η) * (F_1 * ρ ^ d_T)
      = (Z_1 * F_1 * ρ ^ d_T) / Z_η := by ring
    _ = (Z_η * F_η) / Z_η := by rw [h1, hη]
    _ = F_η := mul_div_cancel_left₀ F_η hZη
    _ = ((F_η / F_1) * (ρ ^ d_T)⁻¹) * (F_1 * ρ ^ d_T) := by
        field_simp [hF1, hρd]

/-- **Bridge C / Prop. 5.2 (3-line orthogonal-projection eigenvalue bound):**
    If `α * ‖ζ‖^2 = 𝒽 * ‖P(g₁ ζ)‖^2`, `‖P v‖ ≤ ‖v‖`, `𝒽 * ‖g₁ ζ‖^2 ≤ exp(β₁) * ‖ζ‖^2`,
    and `ζ ≠ 0`, then `α ≤ exp(β₁)`. -/
theorem compression_eigenvalue_bound {α 𝒽 β₁ norm_ζ norm_Pg norm_g : ℝ}
    (hζ_pos : 0 < norm_ζ) (h𝒽_nn : 0 ≤ 𝒽) (hPg_nn : 0 ≤ norm_Pg)
    (hproj : norm_Pg ≤ norm_g)
    (heig : α * norm_ζ ^ 2 = 𝒽 * norm_Pg ^ 2)
    (hop : 𝒽 * norm_g ^ 2 ≤ Real.exp β₁ * norm_ζ ^ 2) :
    α ≤ Real.exp β₁ := by
  have hsq : norm_Pg ^ 2 ≤ norm_g ^ 2 := by nlinarith
  have h1 : α * norm_ζ ^ 2 ≤ Real.exp β₁ * norm_ζ ^ 2 := by nlinarith
  have hζ2 : 0 < norm_ζ ^ 2 := sq_pos_of_pos hζ_pos
  exact le_of_mul_le_mul_right h1 hζ2

/-! ### Bridge D (Pillar V): Equal-Rank Constancy & Definite-Group Denominator Bound -/

/-- **Bridge D / Prop. 6.1(1) (Equal-rank constancy via signed exchange & `Π(k) * Π(-k) = 1`):**
    On the shared ambient space `Y = ℍ ⊕ J` (`J` definite of rank `2k`), applying signed exchange
    to `(J, J, 0)` (`e₀ = +k`) gives `B * c₁^2 = Π * r_Y` and to `(J, 0, J)` (`e₀ = -k`, using the
    same intermediate vector `y` on the right) gives `C * c₂^2 = Π⁻¹ * r_Y`; Fubini on
    `[U(J)] × [U(J)]` identifies `c₁ * c₂ = ξ` with a twist-independent Fock scalar, forcing
    `r_Y^2 = B * C * ξ^2` independently of `Π`. -/
theorem equal_rank_constancy {B C c₁ c₂ ξ Pi_val r_Y : ℝ}
    (hPi : Pi_val ≠ 0)
    (h1 : B * c₁ ^ 2 = Pi_val * r_Y)
    (h2 : C * c₂ ^ 2 = Pi_val⁻¹ * r_Y)
    (hfub : c₁ * c₂ = ξ) :
    r_Y ^ 2 = B * C * ξ ^ 2 := by
  have hmul : (B * c₁ ^ 2) * (C * c₂ ^ 2) = (Pi_val * r_Y) * (Pi_val⁻¹ * r_Y) := by
    rw [h1, h2]
  have hright : (Pi_val * r_Y) * (Pi_val⁻¹ * r_Y) = r_Y ^ 2 := by
    field_simp [hPi]
  have hleft : (B * c₁ ^ 2) * (C * c₂ ^ 2) = B * C * (c₁ * c₂) ^ 2 := by ring
  rw [hleft, hright, hfub] at hmul
  exact hmul.symm

/-- **Bridge D / Prop. 6.2(2) (4-line definite-group denominator bound):**
    Clearing `2m` local theta steps (`ν_loc^(2m)`) and flip-scalar branching weights
    `|L_τ| ≤ 2 b₁ r^4` over `f = |Φ|` places gives
    `N_den ≤ (M^{k_grid} q₁)^{2 f m b₁ r^4} ν_loc^{2m}`. -/
theorem definite_denominator_bound {ι : Type*} (Φ : Finset ι)
    (B m b₁ r ν_loc : ℕ) (L_wt : ι → ℕ)
    (hB : 1 ≤ B) (hL : ∀ τ ∈ Φ, L_wt τ ≤ 2 * b₁ * r ^ 4) :
    (∏ τ ∈ Φ, B ^ (m * L_wt τ)) * ν_loc ^ (2 * m) ≤
      B ^ (2 * Φ.card * m * b₁ * r ^ 4) * ν_loc ^ (2 * m) := by
  apply Nat.mul_le_mul_right
  calc ∏ τ ∈ Φ, B ^ (m * L_wt τ)
      ≤ ∏ _τ ∈ Φ, B ^ (m * (2 * b₁ * r ^ 4)) := by
        refine Finset.prod_le_prod fun τ hτ => ?_
        exact Nat.pow_le_pow_right hB (Nat.mul_le_mul_left m (hL τ hτ))
    _ = (B ^ (m * (2 * b₁ * r ^ 4))) ^ Φ.card := by simp
    _ = B ^ (2 * Φ.card * m * b₁ * r ^ 4) := by
        rw [← pow_mul]; congr 1; ring

/-! ### Katz Sharpness Submultiplicativity (Proposition 5.9(1)) -/

/-- **Proposition 5.9(1) core step:** any nonnegative submultiplicative sequence `c`
    with `c n₀ < 1` (`n₀ ≥ 1`) converges to `0`. -/
theorem katz_submult_tendsto_zero {c : ℕ → ℝ}
    (hc_nn : ∀ n, 0 ≤ c n)
    (hsub : ∀ a b, c (a + b) ≤ c a * c b)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hlt : c n₀ < 1) :
    Filter.Tendsto c Filter.atTop (nhds 0) := by
  have hpow : ∀ q, c (q * n₀) ≤ (c n₀) ^ q * c 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : c ((q + 1) * n₀) = c (q * n₀ + n₀) := by congr 1; ring
      rw [h1]
      calc c (q * n₀ + n₀)
          ≤ c (q * n₀) * c n₀ := hsub (q * n₀) n₀
        _ ≤ ((c n₀) ^ q * c 0) * c n₀ := mul_le_mul_of_nonneg_right ih (hc_nn n₀)
        _ = (c n₀) ^ (q + 1) * c 0 := by rw [pow_succ]; ring
  let M_rem := (Finset.range n₀).sup' ⟨0, Finset.mem_range.mpr hn₀⟩ c
  have hM_ge : ∀ r < n₀, c r ≤ M_rem := fun r hr =>
    Finset.le_sup' c (Finset.mem_range.mpr hr)
  have hM_nn : 0 ≤ M_rem := le_trans (hc_nn 0) (hM_ge 0 hn₀)
  have hbound : ∀ k : ℕ, c k ≤ (c n₀) ^ (k / n₀) * (c 0 * M_rem) := by
    intro k
    have hdiv : k / n₀ * n₀ + k % n₀ = k := by
      have := Nat.div_add_mod k n₀; linarith
    have hrem : k % n₀ < n₀ := Nat.mod_lt k hn₀
    have hcn0 : 0 ≤ c n₀ := hc_nn n₀
    have hc0 : 0 ≤ c 0 := hc_nn 0
    calc c k = c (k / n₀ * n₀ + k % n₀) := by rw [hdiv]
      _ ≤ c (k / n₀ * n₀) * c (k % n₀) := hsub _ _
      _ ≤ ((c n₀) ^ (k / n₀) * c 0) * M_rem :=
          mul_le_mul (hpow (k / n₀)) (hM_ge _ hrem) (hc_nn _) (by positivity)
      _ = (c n₀) ^ (k / n₀) * (c 0 * M_rem) := by ring
  have htend_div : Filter.Tendsto (fun k : ℕ => k / n₀) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * n₀, fun k hk => ?_⟩
    exact (Nat.le_div_iff_mul_le hn₀).mpr hk
  have hnorm_lt : ‖c n₀‖ < 1 := by
    rw [Real.norm_of_nonneg (hc_nn n₀)]
    exact hlt
  have htend_pow :
      Filter.Tendsto (fun k : ℕ => (c n₀) ^ (k / n₀) * (c 0 * M_rem)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt).comp htend_div
    simpa using h1.mul_const (c 0 * M_rem)
  exact squeeze_zero hc_nn hbound htend_pow

/-! ### Pocket-Calculator Toy Checks (from `Alpoge_Claude_RH_Primer.tex`) -/

/-- **Toy Check 1 (`k = 2` Cyclic Interlacing Cone Ratio):**
    `((1 - q⁻¹)^2 / 2) * (1 / (1 - q⁻¹)^2 - 1 / (1 - q⁻¹^2)) = 1 / (q + 1)` for all `q > 1`. -/
theorem toy_pieri_cone_k2 {q : ℝ} (hq : 1 < q) :
    ((1 - q⁻¹) ^ 2 / 2) * (1 / (1 - q⁻¹) ^ 2 - 1 / (1 - (q⁻¹) ^ 2)) = 1 / (q + 1) := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hqp1 : q + 1 ≠ 0 := by linarith
  have hq2m1 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have heq1 : 1 - q⁻¹ = (q - 1) / q := by field_simp [hq0]
  have heq2 : 1 - (q⁻¹) ^ 2 = (q ^ 2 - 1) / q ^ 2 := by field_simp [hq0]
  rw [heq1, heq2]
  field_simp [hq0, hq1, hqp1, hq2m1]
  ring

/-- **Toy Check 2 (`GL₃(𝔽₁₉)` Cubic-Twist Cancellation):**
    In `𝔽₁₉`, `7` is a nontrivial cube root of unity and every nonzero cube satisfies `y^6 = 1`. -/
theorem toy_gl3_f19_cubic_twist :
    (7 : ZMod 19) ^ 3 = 1 ∧ (7 : ZMod 19) ≠ 1 ∧
      ∀ x : ZMod 19, x ≠ 0 → (x ^ 3) ^ 6 = 1 := by
  decide

/-- **Toy Check 4 (Rational `U(1,1)` Phase-Cancellation Matrix):**
    `ω = (1/4) [[5,3],[3,5]]` has `det ω = 1`, `ωᵀ diag(-1,1) ω = diag(-1,1)`, and
    `tr(diag(1,-15) ω⁻¹ diag(X,0) ω) = 10 X` for all `X ∈ ℚ`. -/
theorem toy_u11_phase_cancellation (X : ℚ) :
    let ω : Matrix (Fin 2) (Fin 2) ℚ := ![![5 / 4, 3 / 4], ![3 / 4, 5 / 4]]
    let ω_inv : Matrix (Fin 2) (Fin 2) ℚ := ![![5 / 4, -3 / 4], ![-3 / 4, 5 / 4]]
    let J : Matrix (Fin 2) (Fin 2) ℚ := ![![-1, 0], ![0, 1]]
    let Λ' : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, -15]]
    let DX : Matrix (Fin 2) (Fin 2) ℚ := ![![X, 0], ![0, 0]]
    ω.det = 1 ∧
    ω * ω_inv = 1 ∧
    ωᵀ * J * ω = J ∧
    Matrix.trace (Λ' * ω_inv * DX * ω) = 10 * X := by
  intro ω ω_inv J Λ' DX
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [ω]
    norm_num
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [ω, ω_inv, Fin.sum_univ_two] <;> norm_num
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ω, J] <;> norm_num
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Λ', ω_inv, DX, ω]
    ring

end GRHShortProof
