module

public import HighDimensionalNeumannPolya.UniformSourceResolventTrace
public import HighDimensionalNeumannPolya.SpectralTraceLogResolventBridge

/-!
The source trace estimate is exactly the scalar relative-resolvent
error of its identified quantum operator and literal scalar symbol.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem SourceRelativeResolventTraceEstimate.relative_error_bound
    {Ω : Opens (Point d)} {hfinite : volume (Ω : Set (Point d)) < ∞}
    {τ : ℝ≥0} {hτ : 0 < τ} {ε : ℝ≥0} {t : ℝ}
    {a x h v : SupportedComplexSourceFactor ε t d} {Λ error : ℝ}
    (he : SourceRelativeResolventTraceEstimate Ω hfinite hτ a x h v Λ error)
    (A : TraceOperator (FreeL2 d) (FreeL2 d)) (ν : Point d → ℂ)
    (hA : sourceThreeWeightNumerator Ω hτ a x h = A.operator)
    (hv : ∀ ξ, v.factor.value (physicalMomentum ξ) =
      (1 - (Λ⁻¹ : ℂ) * ν ξ)⁻¹ - 1) :
    ‖scalarRelativeResolventTraceError A ν (domainVolume (Ω : Set (Point d))) Λ‖ ≤
      error := by
  have hb := he.trace_bound
  rw [he.trace_identity, hA] at hb
  have hi : (∫ ξ, v.factor.value (physicalMomentum ξ)) =
      ∫ ξ, (1 - (Λ⁻¹ : ℂ) * ν ξ)⁻¹ - 1 :=
    integral_congr_ae (Filter.Eventually.of_forall hv)
  rw [hi] at hb
  exact hb

end HighDimensionalNeumannPolya
