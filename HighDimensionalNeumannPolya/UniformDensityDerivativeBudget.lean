module

public import HighDimensionalNeumannPolya.AlmostAnalyticUniformDensityEstimate

/-!
A common finite derivative L1 budget supplies the anti-holomorphic area
coefficient for every smooth compact density. The cutoff constant is
chosen before the density, its support, its budget and the strip height.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def almostAnalyticDensityDerivativeConstant (N : ℕ) (A B r : ℝ) : ℝ :=
  A * (N.factorial : ℝ)⁻¹ +
    B * (r ^ N)⁻¹ * ∑ a ∈ Finset.range (N + 1), (a.factorial : ℝ)⁻¹

theorem almostAnalyticDensityDerivativeConstant_nonneg (N : ℕ)
    {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) :
    0 ≤ almostAnalyticDensityDerivativeConstant N A B r := by
  unfold almostAnalyticDensityDerivativeConstant
  positivity

theorem almostAnalyticL1HeightCoefficient_le_derivative_budget
    (f : ℝ → ℂ) (N : ℕ) {A B r D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hder : ∀ a : ℕ, a ≤ N + 1 → densityDerivativeL1 f a ≤ D) :
    almostAnalyticL1HeightCoefficient f N A B r ≤
      almostAnalyticDensityDerivativeConstant N A B r * D := by
  have hsum : (∑ a ∈ Finset.range (N + 1),
      (a.factorial : ℝ)⁻¹ * densityDerivativeL1 f a) ≤
      (∑ a ∈ Finset.range (N + 1), (a.factorial : ℝ)⁻¹) * D := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (hder a (Finset.mem_range.mp ha).le)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  unfold almostAnalyticL1HeightCoefficient almostAnalyticDensityDerivativeConstant
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (hder (N + 1) le_rfl)
      (mul_nonneg hA (inv_nonneg.mpr (Nat.cast_nonneg _))))
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg hB
      (inv_nonneg.mpr (pow_nonneg hr _))))).trans_eq (by ring)

theorem exists_uniform_density_anti_height_bound
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ D : ℝ, 0 ≤ D →
        (∀ a : ℕ, a ≤ N + 1 → densityDerivativeL1 f a ≤ D) →
          ∀ U ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) U,
            (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
              ((s : ℂ) + Complex.I * u)‖) ≤ C * D * (U ^ (N + 1))⁻¹ * u ^ N := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((smooth_iteratedDeriv hχ 1).continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hχbound : ∀ v ∈ Icc (0 : ℝ) 1, |χ v| ≤ |A| := by
    intro v hv
    have h : |χ v| ≤ A := by simpa only [Real.norm_eq_abs] using hA v hv
    exact h.trans (le_abs_self A)
  have hdχbound : ∀ v ∈ Icc (0 : ℝ) 1, |deriv χ v| ≤ |B| := by
    intro v hv
    have h : |deriv χ v| ≤ B := by
      simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hB v hv
    exact h.trans (le_abs_self B)
  let K := almostAnalyticDensityDerivativeConstant N |A| |B| r
  have hK : 0 ≤ K :=
    almostAnalyticDensityDerivativeConstant_nonneg N (abs_nonneg A) (abs_nonneg B) hr.le
  refine ⟨K + 1, by linarith, ?_⟩
  intro f hf hc D hD hder U hU u hu
  calc
    _ ≤ almostAnalyticL1Coefficient f N |A| |B| r U * u ^ N :=
      integral_norm_almostAnalyticExtension_anti_le hf hc hχ (abs_nonneg _) (abs_nonneg _)
        hr hU.1 hu.1 hu.2 (hu.2.trans hU.2) hcut hχbound hdχbound N
    _ ≤ almostAnalyticL1HeightCoefficient f N |A| |B| r * (U ^ (N + 1))⁻¹ * u ^ N :=
      mul_le_mul_of_nonneg_right
        (almostAnalyticL1Coefficient_le_inverse_height f N (abs_nonneg _) hU.1 hU.2)
        (pow_nonneg hu.1.le _)
    _ ≤ (K * D) * (U ^ (N + 1))⁻¹ * u ^ N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (almostAnalyticL1HeightCoefficient_le_derivative_budget f N
            (abs_nonneg _) (abs_nonneg _) hr.le hder)
          (inv_nonneg.mpr (pow_nonneg hU.1.le _))) (pow_nonneg hu.1.le _)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hD)
        (inv_nonneg.mpr (pow_nonneg hU.1.le _))) (pow_nonneg hu.1.le _)

end HighDimensionalNeumannPolya
