module

public import HighDimensionalNeumannPolya.RadialSquarePaths

/-!
Trace class and exact trace cancellation for the literal supported
squared-position kernel. The endpoint multipliers can be complex.
No dimension threshold or heat-content estimate is needed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supportedPolynomialBoundedSymbol_frozenSupported
    {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hsf : PhysicalSupported ε t f)
    (ξ : Point d) (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
    (supportedPolynomialBoundedSymbol hf hsf).symbol ξ = 0 := by
  change (physicalRealSymbol f ξ : ℂ) = 0
  have hx : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < 0 := by
    rwa [physicalXSymbol_physicalMomentum]
  simp only [physicalRealSymbol, hsf _ hx, Complex.ofReal_zero]

theorem frozenSupported_squareSandwich_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    IsTraceClass (l.operator volume *
      shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) β t) *
        u.operator volume) ∧
      operatorTrace (l.operator volume *
        shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) β t) *
          u.operator volume) = 0 := by
  have hA := frozenSupported_positionSandwich_isTraceClass Ω hfinite β t l u hl hu
  change IsTraceClass (l.operator volume *
    momentumDoubleCommutator _ (positionProjection Ω) * u.operator volume) ∧
    operatorTrace (l.operator volume *
      momentumDoubleCommutator _ (positionProjection Ω) * u.operator volume) = 0
  rw [momentumDoubleCommutator_sandwich]
  exact momentumDoubleCommutator_trace_zero _ hA

theorem supportedSquarePositionOperator_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) :
    IsTraceClass (supportedSquarePositionOperator Ω hf hg hsf hsg) ∧
      operatorTrace (supportedSquarePositionOperator Ω hf hg hsf hsg) = 0 := by
  simpa only [supportedSquarePositionOperator, ← ContinuousLinearMap.mul_def, mul_assoc] using
    frozenSupported_squareSandwich_trace_zero Ω hfinite ε t
      (supportedPolynomialBoundedSymbol hf hsf) (supportedPolynomialBoundedSymbol hg hsg)
      (supportedPolynomialBoundedSymbol_frozenSupported hf hsf)
      (supportedPolynomialBoundedSymbol_frozenSupported hg hsg)

end HighDimensionalNeumannPolya
