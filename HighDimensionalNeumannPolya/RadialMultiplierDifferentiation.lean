module

public import HighDimensionalNeumannPolya.CompactSmoothTranslation
public import HighDimensionalNeumannPolya.MomentumTranslationWords

/-!
Operator-norm derivatives of the literal translated compact radial
symbols on momentum L². Compact support is derived from the actual
finite momentum ball, and is not an extra hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

namespace CompactRadialProfile

def momentumFunction (u : CompactRadialProfile) (v : ℝ) (ξ : Point d) : ℂ :=
  u.profile (shellX d v ξ)

theorem momentumFunction_smooth (u : CompactRadialProfile) (v : ℝ) :
    ContDiff ℝ ∞ (u.momentumFunction (d := d) v) := by
  have hs : ContDiff ℝ ∞ (fun ξ : Point d => shellX d v ξ) :=
    contDiff_const.sub ((contDiff_id.const_smul (2 * Real.pi)).norm_sq ℝ)
  exact Complex.ofRealCLM.contDiff.comp (u.smooth.comp hs)

theorem momentumFunction_compact (u : CompactRadialProfile) (v : ℝ) :
    HasCompactSupport (u.momentumFunction (d := d) v) := by
  let t := v + u.radius
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Point d) R)
  intro ξ hξ
  have hR : (R : ℝ) < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  have hz := u.symbol_supported (d := d) (v := v) (t := t) (le_refl t) ξ
    (by rw [← frozenXSymbol_zero_eq_shellX]; exact frozenXSymbol_neg_outside _ _ _ ξ hR)
  exact hz

def momentumDirectionalSymbol (u : CompactRadialProfile) (v : ℝ) (e : Point d) :
    BoundedSymbol (Point d) :=
  continuousBoundedSymbol (compactSmoothDirectional (u.momentumFunction v)
    (u.momentumFunction_smooth v) (u.momentumFunction_compact v) e)

theorem translatedMomentumFunction_operator (u : CompactRadialProfile)
    (v t : ℝ) (e : Point d) :
    continuousMultiplier volume
      (translateContinuous
        (compactSmoothBounded (u.momentumFunction v) (u.momentumFunction_smooth v).continuous
          (u.momentumFunction_compact v)) e t) =
        (translatedBoundedSymbol (t • e) (u.symbol v)).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rfl

theorem translatedMomentumDirectional_operator (u : CompactRadialProfile)
    (v t : ℝ) (e : Point d) :
    continuousMultiplier volume
      (translateContinuous (compactSmoothDirectional (u.momentumFunction v)
        (u.momentumFunction_smooth v) (u.momentumFunction_compact v) e) e t) =
        (translatedBoundedSymbol (t • e) (u.momentumDirectionalSymbol v e)).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rfl

theorem hasDerivAt_translatedSymbol (u : CompactRadialProfile) (v t : ℝ) (e : Point d) :
    HasDerivAt (fun s => (translatedBoundedSymbol (s • e) (u.symbol v)).operator volume)
      ((translatedBoundedSymbol (t • e) (u.momentumDirectionalSymbol v e)).operator volume) t := by
  have h := hasDerivAt_translatedContinuousMultiplier volume (u.momentumFunction v)
    (u.momentumFunction_smooth v) (u.momentumFunction_compact v) e t
  simpa only [u.translatedMomentumFunction_operator, u.translatedMomentumDirectional_operator] using h

end CompactRadialProfile

end HighDimensionalNeumannPolya
