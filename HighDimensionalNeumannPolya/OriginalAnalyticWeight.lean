module

public import HighDimensionalNeumannPolya.OriginalAnalyticMultipliers
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
The manuscript's literal weight F = 1 + eta₀(X) g. It is a bounded
multiplier at each fixed dimension, equals 1 + g on X ≥ 0, and is
at least one everywhere. No global bound on g is imposed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalAnalyticWeight (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) : ℝ :=
  1 + Real.smoothTransition (frozenXSymbol ε p t ξ + 1) * regularization ε ξ

theorem originalAnalyticWeight_continuous (ε : ℝ≥0) (p t : ℝ) :
    Continuous (originalAnalyticWeight (d := d) ε p t) :=
  continuous_const.add
    ((Real.smoothTransition.continuous.comp
      ((frozenXSymbol_continuous ε p t).add continuous_const)).mul
        (regularization_continuous ε))

theorem originalAnalyticWeight_ge_one (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) :
    1 ≤ originalAnalyticWeight ε p t ξ :=
  le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
    (regularization_nonneg ε ξ))

theorem originalAnalyticWeight_eq (ε : ℝ≥0) (p t : ℝ) (ξ : Point d)
    (hξ : 0 ≤ frozenXSymbol ε p t ξ) :
    originalAnalyticWeight ε p t ξ = 1 + regularization ε ξ := by
  unfold originalAnalyticWeight
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem originalAnalyticWeight_le (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) :
    originalAnalyticWeight ε p t ξ ≤
      1 + 40 * ε * (1 + 2 * Real.pi * frozenFrequencyRadius ε p (t + 1)) := by
  by_cases hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε p (t + 1)
  · have hg := regularization_le ε ξ
    have hnorm : ‖physicalMomentum ξ‖ ≤
        2 * Real.pi * frozenFrequencyRadius ε p (t + 1) := by
      rw [norm_physicalMomentum]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    have heta := mul_le_of_le_one_left (regularization_nonneg ε ξ)
      (Real.smoothTransition.le_one (frozenXSymbol ε p t ξ + 1))
    exact add_le_add le_rfl (heta.trans (hg.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hnorm) (by positivity))))
  · have hx := frozenXSymbol_neg_outside ε p (t + 1) ξ (lt_of_not_ge hξ)
    have he : frozenXSymbol ε p (t + 1) ξ = frozenXSymbol ε p t ξ + 1 := by
      unfold frozenXSymbol
      ring
    rw [he] at hx
    unfold originalAnalyticWeight
    rw [Real.smoothTransition.zero_of_nonpos hx.le, zero_mul, add_zero]
    exact le_add_of_nonneg_right (by positivity)

def originalAnalyticWeightSymbol (ε : ℝ≥0) (p t : ℝ) : BoundedSymbol (Point d) where
  symbol ξ := originalAnalyticWeight ε p t ξ
  measurable := Complex.measurable_ofReal.comp
    (originalAnalyticWeight_continuous ε p t).measurable
  bound := ⟨1 + 40 * ε * (1 + 2 * Real.pi * frozenFrequencyRadius ε p (t + 1)),
    by positivity⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans
        (originalAnalyticWeight_ge_one ε p t ξ))]
    exact originalAnalyticWeight_le ε p t ξ

theorem originalAnalyticWeightSymbol_real (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) :
    ((originalAnalyticWeightSymbol ε p t).symbol ξ).im = 0 := rfl

theorem originalAnalyticWeightSymbol_ge_one (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) :
    1 ≤ ((originalAnalyticWeightSymbol ε p t).symbol ξ).re :=
  originalAnalyticWeight_ge_one ε p t ξ

theorem frozenDSymbol_norm_on_positiveX (ε : ℝ≥0) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (ξ : Point d) (hξ : 0 < frozenXSymbol ε ((d : ℝ) / 2) t ξ) :
    |frozenDSymbol ε t r ξ| ≤
      |t| + 44 * ε * (1 + 2 * Real.pi *
        frozenFrequencyRadius ε ((d : ℝ) / 2) t) + 4 * (ε : ℝ) ^ 2 := by
  have hnorm : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) t := by
    by_contra hn
    exact (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ (lt_of_not_ge hn)).not_gt hξ
  have hg := (regularizationWeight (d := d) ε
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t)).abs_le ξ hnorm
  change |regularization ε ξ| ≤ 40 * ε * (1 + 2 * Real.pi *
    frozenFrequencyRadius ε ((d : ℝ) / 2) t) at hg
  rw [abs_of_nonneg (regularization_nonneg ε ξ)] at hg
  rw [abs_of_nonneg (hδ.le.trans (hδt.trans (frozenDSymbol_ge ε t r ξ hr)))]
  have hu := frozenDSymbol_regularization_upper ε t r ξ hr
  nlinarith only [hu, hg, le_abs_self t]

end HighDimensionalNeumannPolya
