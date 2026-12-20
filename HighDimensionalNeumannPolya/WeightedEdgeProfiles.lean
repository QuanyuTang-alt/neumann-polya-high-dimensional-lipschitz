module

public import HighDimensionalNeumannPolya.WeightedEdgeHeat
public import HighDimensionalNeumannPolya.EdgeProfileConvergence

/-!
Unconditional scalar weighted heat bounds for all five actual profiles,
uniform in the domain, dimension, shell shift, and regularization scale.
The operator/kernel identification remains a separate obligation.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def weightedEdgeHeatConstant (C : ℝ) (M N : ℕ) : ℝ :=
  edgeWeightConstant C N * (7920 * polynomialExpConstant (2 * N + 2 * M) * Real.log 2) +
    edgeSizeConstant C N * (8 * polynomialExpConstant (2 * N + 2 * M + 1) /
      tailHeatDeficit 1)

theorem weightedEdgeHeatConstant_nonneg (C : ℝ) (M N : ℕ) :
    0 ≤ weightedEdgeHeatConstant C M N := by
  unfold weightedEdgeHeatConstant
  have hp₁ := (polynomialExpConstant_pos (2 * N + 2 * M)).le
  have hp₂ := (polynomialExpConstant_pos (2 * N + 2 * M + 1)).le
  have htail := (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  exact add_nonneg
    (mul_nonneg (edgeWeightConstant_nonneg C N)
      (mul_nonneg (mul_nonneg (by norm_num) hp₁) hlog))
    (mul_nonneg (edgeSizeConstant_nonneg C N)
      (div_nonneg (mul_nonneg (by norm_num) hp₂) htail))

theorem integral_weightedEdgeIntegral_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    (∫ v, weightedEdgeIntegral f N t v ∂indicatorSpectrum Ω hfinite) ≤
      weightedEdgeHeatConstant C M N * Real.exp t *
        normalizedHeatLoss Ω hfinite (1 / 4) := by
  have hb := integral_weightedEdgeIntegral_relative_le Ω hfinite hpos h hf hd ht ht1
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ)) N
  apply hb.trans_eq
  unfold weightedEdgeHeatConstant
  norm_num only [div_one, mul_one]
  ring

theorem integral_weightedEdgeIntegral_uniform_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    (∫ v, weightedEdgeIntegral f N t v ∂indicatorSpectrum Ω hfinite) ≤
      weightedEdgeHeatConstant C M N * Real.exp 1 *
        normalizedHeatLoss Ω hfinite (1 / 4) := by
  apply (integral_weightedEdgeIntegral_heat_le Ω hfinite hpos h hf hd ht ht1 N).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht1)
      (weightedEdgeHeatConstant_nonneg C M N))
    (normalizedHeatLoss_nonneg Ω hfinite (1 / 4))

theorem integral_sharpEdgeProfile_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) (b : EdgeKind) :
    (∫ v, weightedEdgeIntegral (sharpEdgeProfile b) N t v ∂indicatorSpectrum Ω hfinite) ≤
      weightedEdgeHeatConstant (edgeProfileConstant 1 b) (edgeProfileDegree b) N *
        Real.exp 1 * normalizedHeatLoss Ω hfinite (1 / 4) :=
  integral_weightedEdgeIntegral_uniform_heat_le Ω hfinite hpos
    (sharpEdgeProfile_bounds b) (continuous_sharpEdgeProfile b).measurable hd ht ht1 N

theorem integral_regularizedEdgeProfile_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t a : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (N : ℕ) (b : EdgeKind) :
    (∫ v, weightedEdgeIntegral (regularizedEdgeProfile a b) N t v
      ∂indicatorSpectrum Ω hfinite) ≤
      weightedEdgeHeatConstant (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b)
        (edgeProfileDegree b) N * Real.exp 1 * normalizedHeatLoss Ω hfinite (1 / 4) :=
  integral_weightedEdgeIntegral_uniform_heat_le Ω hfinite hpos
    (regularizedEdgeProfile_bounds ha b) (continuous_regularizedEdgeProfile a b).measurable
    hd ht ht1 N

theorem integral_profileDifference_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t a : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (N : ℕ) (b : EdgeKind) :
    (∫ v, weightedEdgeIntegral
      (fun x => regularizedEdgeProfile a b x - sharpEdgeProfile b x) N t v
        ∂indicatorSpectrum Ω hfinite) ≤
      weightedEdgeHeatConstant
        (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b + edgeProfileConstant 1 b)
        (edgeProfileDegree b) N * Real.exp 1 * normalizedHeatLoss Ω hfinite (1 / 4) :=
  integral_weightedEdgeIntegral_uniform_heat_le Ω hfinite hpos
    (regularizedEdgeProfile_difference_bounds ha b)
    ((continuous_regularizedEdgeProfile a b).sub (continuous_sharpEdgeProfile b)).measurable
    hd ht ht1 N

end HighDimensionalNeumannPolya
