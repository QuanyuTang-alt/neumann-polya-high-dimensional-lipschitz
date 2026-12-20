module

public import HighDimensionalNeumannPolya.FrequencyCompression
public import HighDimensionalNeumannPolya.ShellCompression

/-!
A multiplier supported in the frequency ball factors through the actual
coefficient space. This justifies inserting a frequency projection between
two position operators; compression alone does not preserve their product.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem supportedMultiplier_factorization (R : ℝ≥0) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) :
    m.operator volume = (coefficientInclusion R).comp
      ((coefficientSymbolMultiplier R m).comp (frequencyProjection R)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [m.operator_coeFn volume f,
    coefficientSymbolMultiplier_coeFn R m (frequencyProjection R f),
    frequencyProjection_coeFn R f] with ξ h₁ h₂ h₃
  change m.operator volume f ξ =
    (coefficientSymbolMultiplier R m (frequencyProjection R f)).val ξ
  rw [h₁, h₂, h₃]
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, hm ξ (by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ), zero_mul]
    rw [zero_mul]

theorem frequencyCompression_supported_middle (R : ℝ≥0)
    (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0)
    (A B : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (A * m.operator volume * B) =
      frequencyCompression R A * coefficientSymbolMultiplier R m *
        frequencyCompression R B := by
  rw [supportedMultiplier_factorization R m hm]
  simp only [frequencyCompression, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]

theorem frozenXSymbol_zero_eq_shellX (t : ℝ) (ξ : Point d) :
    frozenXSymbol 0 ((d : ℝ) / 2) t ξ = shellX d t ξ := by
  simp only [frozenXSymbol, regularization, NNReal.coe_zero, mul_zero, zero_mul, add_zero,
    shellX]

theorem shellProfileSymbol_supported {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    ∀ ξ : Point d, (frozenFrequencyRadius 0 ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ →
      (shellProfileSymbol f C M h hf t).symbol ξ = 0 := by
  intro ξ hξ
  have hx := frozenXSymbol_neg_outside 0 ((d : ℝ) / 2) t ξ hξ
  rw [frozenXSymbol_zero_eq_shellX] at hx
  change (f (shellX d t ξ) : ℂ) = 0
  rw [h.zero _ hx.le, Complex.ofReal_zero]

end HighDimensionalNeumannPolya.ComplexNeumann
