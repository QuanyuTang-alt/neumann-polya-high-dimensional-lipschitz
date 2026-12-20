module

public import HighDimensionalNeumannPolya.MultiplierFunctionalCalculus
public import HighDimensionalNeumannPolya.FreeLocalizedTrace

/-! Actual bounded scalar tests of multipliers and their localized traces. -/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def boundedSymbolRealTest (m : BoundedSymbol (Point d)) (f : ℝ → ℂ)
    (hf : Measurable f) (b : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ b) : BoundedSymbol (Point d) where
  symbol ξ := f (m.symbol ξ).re
  measurable := hf.comp (Complex.measurable_re.comp m.measurable)
  bound := b
  norm_le _ := hb _

theorem boundedSymbolRealTest_cfc (m : BoundedSymbol (Point d)) (f : ℝ → ℂ)
    (hf : Continuous f) (b : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ b) :
    cfc (fun z : ℂ => f z.re) (m.operator volume) =
      (boundedSymbolRealTest m f hf.measurable b hb).operator volume :=
  m.cfc_eq_of_symbol_eq _ _ (hf.comp Complex.continuous_re) (fun _ => rfl)

theorem boundedSymbolRealTest_supported (m : BoundedSymbol (Point d)) (f : ℝ → ℂ)
    (hf : Measurable f) (hf₀ : f 0 = 0) (b : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ b)
    (R : ℝ≥0) (hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) :
    ∀ ξ, (R : ℝ) < ‖ξ‖ → (boundedSymbolRealTest m f hf b hb).symbol ξ = 0 := by
  intro ξ hξ
  change f (m.symbol ξ).re = 0
  rw [hs ξ hξ, Complex.zero_re, hf₀]

theorem boundedSymbolRealTest_position_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d)) (f : ℝ → ℂ)
    (hf : Continuous f) (hf₀ : f 0 = 0) (b : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ b)
    (R : ℝ≥0) (hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) :
    IsTraceClass (positionProjection Ω * cfc (fun z : ℂ => f z.re) (m.operator volume) *
      positionProjection Ω) ∧
      operatorTrace (positionProjection Ω * cfc (fun z : ℂ => f z.re) (m.operator volume) *
        positionProjection Ω) =
          (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, f (m.symbol ξ).re := by
  let n := boundedSymbolRealTest m f hf.measurable b hb
  have hn := boundedSymbolRealTest_supported m f hf.measurable hf₀ b hb R hs
  rw [boundedSymbolRealTest_cfc m f hf b hb]
  exact supported_positionMultiplier_trace Ω hfinite R n hn
    (boundedSymbol_norm_sq_integrable_of_support n R (by
      intro ξ hξ
      exact hn ξ (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)))

end HighDimensionalNeumannPolya
