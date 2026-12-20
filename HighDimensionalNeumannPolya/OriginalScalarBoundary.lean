module

public import HighDimensionalNeumannPolya.ScalarBoundaryLevelSets
public import HighDimensionalNeumannPolya.ScalarLogBoundary

/-!
Boundary counting limits for the literal rational scalar families.
The central case holds at every nonnegative real active parameter. The
ordinary polynomial case retains the precise positivity conditions on
the shifted active coordinate.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem ordinaryDenominatorPolynomial_shifted_im (Y v l m s u : ℝ) :
    (ordinaryDenominatorPolynomial Y v l m ((s : ℂ) + Complex.I * u)).im =
      4 * u * (v + s) * (Y + 2 * v * s + s ^ 2 - u ^ 2) := by
  simp only [ordinaryDenominatorPolynomial, pow_two, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem ordinaryScalarLog_boundary (Y v l m N s : ℝ) {Λ : ℝ}
    (hΛ : 0 < Λ) (hbase : 0 < Y + 2 * v * s + s ^ 2) (hv : 0 < v + s)
    (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hne : N / ordinaryBoundaryDenominator Y v l m s ≠ Λ) :
    Tendsto (fun u : ℝ =>
      (Complex.log (1 - (Λ⁻¹ : ℂ) *
        ((N : ℂ) / ordinaryDenominatorPolynomial Y v l m
          ((s : ℂ) + Complex.I * u)))).im) (𝓝[>] 0)
      (𝓝 (Real.pi * scalarBoundaryCount
        (N / ordinaryBoundaryDenominator Y v l m s) Λ)) := by
  have hD : 0 < ordinaryBoundaryDenominator Y v l m s :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hbase) (mul_nonneg hl hm)
  have hc : Continuous (fun u : ℝ =>
      ordinaryDenominatorPolynomial Y v l m ((s : ℂ) + Complex.I * u)) := by
    exact (differentiable_ordinaryDenominatorPolynomial Y v l m).continuous.comp
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
  apply tendsto_principalLog_im_quotient_count hΛ hD hne
  · simpa only [Complex.ofReal_zero, mul_zero, add_zero,
      ordinaryDenominatorPolynomial_real] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hcbase : Continuous (fun u : ℝ => Y + 2 * v * s + s ^ 2 - u ^ 2) := by
      fun_prop
    have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < Y + 2 * v * s + s ^ 2 - u ^ 2 := by
      have h := (hcbase.tendsto 0).eventually
        (Ioi_mem_nhds (by simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hbase))
      exact h.filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos, self_mem_nhdsWithin] with u hpu hu
    rw [ordinaryDenominatorPolynomial_shifted_im]
    exact (mul_pos (mul_pos (mul_pos (by norm_num) hu) hv) hpu).le

theorem centralScalarLog_boundary (Y m N s : ℝ) {Λ : ℝ}
    (hΛ : 0 < Λ) (hm : 0 ≤ m) (hD : 0 < centralBoundaryDenominator Y m s)
    (hne : N / centralBoundaryDenominator Y m s ≠ Λ) :
    Tendsto (fun u : ℝ =>
      (Complex.log (1 - (Λ⁻¹ : ℂ) *
        ((N : ℂ) / centralDenominatorPolynomial Y m ((s : ℂ) + Complex.I * u)))).im)
      (𝓝[>] 0)
      (𝓝 (Real.pi * scalarBoundaryCount (N / centralBoundaryDenominator Y m s) Λ)) := by
  have hc : Continuous (fun u : ℝ =>
      centralDenominatorPolynomial Y m ((s : ℂ) + Complex.I * u)) := by
    unfold centralDenominatorPolynomial
    fun_prop
  apply tendsto_principalLog_im_quotient_count hΛ hD hne
  · simpa only [Complex.ofReal_zero, mul_zero, add_zero,
      centralDenominatorPolynomial_real] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rw [centralDenominatorPolynomial_upper_im]
    exact mul_nonneg hu.le hm

variable {d : ℕ}

def ordinaryScalarBoundaryValue (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (b : Point d → ℝ) (s : ℝ) (ξ : Point d) : ℝ :=
  b (physicalMomentum ξ) ^ 2 *
    physicalSignedScalarNumerator ε a t (physicalMomentum ξ) /
    ordinaryBoundaryDenominator (frozenDSymbol ε t r ξ)
      (σ * (physicalMomentum ξ j + r j)) l
      (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)) s

def centralScalarBoundaryValue (ε : ℝ≥0) (a t : ℝ) (r : Point d)
    (b : Point d → ℝ) (s : ℝ) (ξ : Point d) : ℝ :=
  b (physicalMomentum ξ) ^ 2 *
    physicalSignedScalarNumerator ε a t (physicalMomentum ξ) /
    centralBoundaryDenominator (frozenDSymbol ε t r ξ)
      (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)) s

theorem ordinarySignedScalarAnalyticFamily_real (ε : ℝ≥0) (a t l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (b : Point d → ℝ) (s : ℝ) (ξ : Point d) :
    ordinarySignedScalarAnalyticFamily ε a t l r j σ b (s : ℂ) ξ =
      (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ : ℂ) := by
  unfold ordinarySignedScalarAnalyticFamily signedScalarAnalyticFamily
    signedScalarAnalyticNumerator ordinaryFrozenDenominatorPolynomial
    ordinaryScalarBoundaryValue
  dsimp only
  rw [ordinaryDenominatorPolynomial_real, Complex.ofReal_div]

theorem centralSignedScalarAnalyticFamily_real (ε : ℝ≥0) (a t : ℝ)
    (r : Point d) (b : Point d → ℝ) (s : ℝ) (ξ : Point d) :
    centralSignedScalarAnalyticFamily ε a t r b (s : ℂ) ξ =
      (centralScalarBoundaryValue ε a t r b s ξ : ℂ) := by
  unfold centralSignedScalarAnalyticFamily signedScalarAnalyticFamily
    signedScalarAnalyticNumerator centralFrozenDenominatorPolynomial
    centralScalarBoundaryValue
  dsimp only
  rw [centralDenominatorPolynomial_real, Complex.ofReal_div]

theorem ordinaryFrozen_real_linear_pos (ε : ℝ≥0) {δ t s σ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val) :
    0 < frozenDSymbol ε t r ξ + 2 * (σ * (physicalMomentum ξ j + r j)) * s + s ^ 2 := by
  have hse : |s| ≤ ε := hs.trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hre : |r j| ≤ ε := (hr j).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hv : |σ * (physicalMomentum ξ j + r j)| ≤ |physicalMomentum ξ j| + ε := by
    rw [abs_mul, hσ, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) hre)
  have hprod₁ := mul_le_mul_of_nonneg_right hs (abs_nonneg (physicalMomentum ξ j))
  have hprod₂ := mul_le_mul_of_nonneg_right hse ε.coe_nonneg
  have hcoord := regularization_coordinate_lower ε ξ j
  have hprod : |s| * |σ * (physicalMomentum ξ j + r j)| ≤
      regularization ε ξ / 20 + (ε : ℝ) ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left hv (abs_nonneg s)
    nlinarith only [hp, hprod₁, hprod₂, hcoord]
  have he : (ε : ℝ) ^ 2 ≤ δ / 1000 := by
    have hε1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
    nlinarith only [ε.coe_nonneg, hε1, hεδ]
  have hY := frozenDSymbol_regularization_lower ε t r ξ hr
  have hlower : -(2 * (regularization ε ξ / 20 + (ε : ℝ) ^ 2)) ≤
      2 * (σ * (physicalMomentum ξ j + r j)) * s := by
    have ha := neg_abs_le (2 * (σ * (physicalMomentum ξ j + r j)) * s)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
    nlinarith only [ha, hprod]
  nlinarith only [hY, hlower, he, hδt, hδ, regularization_nonneg ε ξ, sq_nonneg s]

theorem ordinaryFrozen_real_active_pos (ε : ℝ≥0) {s σ : ℝ}
    (hε : (ε : ℝ) ≤ 1 / 1000) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hang : 1 / 25 ≤ σ * physicalMomentum ξ j) :
    0 < σ * (physicalMomentum ξ j + r j) + s := by
  have hse : |s| ≤ ε := hs.trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hre : |r j| ≤ ε := (hr j).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hrs : -(ε : ℝ) ≤ σ * r j := by
    have hh := neg_abs_le (σ * r j)
    rw [abs_mul, hσ, one_mul] at hh
    linarith only [hh, hre]
  have hss := neg_abs_le s
  rw [mul_add]
  linarith only [hang, hrs, hss, hse, hε]

theorem ordinarySignedScalarAnalyticFamily_log_boundary (ε : ℝ≥0) (a : ℝ)
    {δ t l s σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (ξ : Point d) (hne : ordinaryScalarBoundaryValue ε a t l r j σ b s ξ ≠ Λ) :
    Tendsto (fun u : ℝ => (Complex.log (1 - (Λ⁻¹ : ℂ) *
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b ((s : ℂ) + Complex.I * u) ξ)).im)
      (𝓝[>] 0)
      (𝓝 (Real.pi * scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ)) := by
  by_cases hb : b (physicalMomentum ξ) = 0
  · simp [ordinarySignedScalarAnalyticFamily, signedScalarAnalyticFamily,
      signedScalarAnalyticNumerator, ordinaryScalarBoundaryValue, hb,
      scalarBoundaryCount, not_lt_of_ge hΛ.le]
  · unfold ordinarySignedScalarAnalyticFamily signedScalarAnalyticFamily
      signedScalarAnalyticNumerator ordinaryFrozenDenominatorPolynomial
    dsimp only
    exact ordinaryScalarLog_boundary _ _ _ _ _ _ hΛ
      (ordinaryFrozen_real_linear_pos ε hδ hδt hε hεδ r ξ hr j hσ hs)
      (ordinaryFrozen_real_active_pos ε hε r ξ hr j hσ hs (hang _ hb))
      hl (FrozenTrial.centralCutoff_nonneg _) hne

theorem centralSignedScalarAnalyticFamily_log_boundary (ε : ℝ≥0)
    (a : ℝ) {t s Λ : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hΛ : 0 < Λ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ)
    (ξ : Point d) (hne : centralScalarBoundaryValue ε a t r b s ξ ≠ Λ) :
    Tendsto (fun u : ℝ => (Complex.log (1 - (Λ⁻¹ : ℂ) *
      centralSignedScalarAnalyticFamily ε a t r b ((s : ℂ) + Complex.I * u) ξ)).im)
      (𝓝[>] 0)
      (𝓝 (Real.pi * scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ)) := by
  unfold centralSignedScalarAnalyticFamily signedScalarAnalyticFamily
    signedScalarAnalyticNumerator centralFrozenDenominatorPolynomial
  dsimp only
  apply centralScalarLog_boundary _ _ _ _ hΛ
    (FrozenTrial.centralCutoff_nonneg _) _ hne
  have hY : 0 < frozenDSymbol ε t r ξ :=
    ht.trans_le (frozenDSymbol_ge ε t r ξ hr)
  unfold centralBoundaryDenominator
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hY)
    (mul_nonneg hs (FrozenTrial.centralCutoff_nonneg _))

end HighDimensionalNeumannPolya
