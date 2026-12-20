module

public import HighDimensionalNeumannPolya.SourceThreeWeightTraceClass

/-! The literal supported scalar reference has the classical compressed trace. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem source_supported_scalar_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {ε : ℝ≥0} {t : ℝ}
    (v : SupportedComplexSourceFactor ε t d) :
    IsTraceClass (positionProjection Ω * v.symbol.operator volume * positionProjection Ω) ∧
      operatorTrace (positionProjection Ω * v.symbol.operator volume * positionProjection Ω) =
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, v.factor.value (physicalMomentum ξ) := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)
  have hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → v.symbol.symbol ξ = 0 := by
    intro ξ hξ
    exact complexSourceBoundedSymbol_frozenSupported v.factor.smooth v.source ξ
      (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ hξ)
  have hi := boundedSymbol_norm_sq_integrable_of_support v.symbol R (by
    intro ξ hξ
    apply hs ξ
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)
  exact supported_positionMultiplier_trace Ω hfinite R v.symbol hs hi

end HighDimensionalNeumannPolya
