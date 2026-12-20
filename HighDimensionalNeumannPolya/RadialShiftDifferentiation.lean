module

public import HighDimensionalNeumannPolya.RadialMultiplierDifferentiation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
The literal radial shift u(s+v) is differentiated in the supremum
norm and then in operator norm. The derivative is the original scalar
derivative profile, with no additional support hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

namespace CompactRadialProfile

def derivative (u : CompactRadialProfile) : CompactRadialProfile where
  profile := deriv u.profile
  smooth := u.smooth.deriv'
  compact := u.compact.deriv

def scalarComplex (u : CompactRadialProfile) (x : ℝ) : ℂ := u.profile x

theorem scalarComplex_smooth (u : CompactRadialProfile) :
    ContDiff ℝ ∞ u.scalarComplex :=
  Complex.ofRealCLM.contDiff.comp u.smooth

theorem scalarComplex_compact (u : CompactRadialProfile) :
    HasCompactSupport u.scalarComplex := by
  apply u.compact.comp_left
  exact Complex.ofReal_zero

theorem scalarComplex_directional (u : CompactRadialProfile) (x : ℝ) :
    fderiv ℝ u.scalarComplex x (1 : ℝ) = (↑(deriv u.profile x) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((u.smooth.differentiable (by simp) x).hasDerivAt)
  have hh : HasDerivAt u.scalarComplex (↑(deriv u.profile x) : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using! h
  rw [fderiv_apply_one_eq_deriv]
  exact hh.deriv

def shellComposition (d : ℕ) : (ℝ →ᵇ ℂ) →L[ℂ] (Point d →ᵇ ℂ) :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ
    ⟨shellX d 0, continuous_shellX d 0⟩

variable {d : ℕ}

theorem shiftedScalar_operator (u : CompactRadialProfile) (v : ℝ) :
    continuousMultiplier volume (shellComposition d
      (translateContinuous
        (compactSmoothBounded u.scalarComplex u.scalarComplex_smooth.continuous
          u.scalarComplex_compact) 1 v)) = (u.symbol v).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (u.profile (shellX d 0 ξ + v * 1) : ℂ) =
    (u.profile (shellX d v ξ) : ℂ)
  congr 2
  unfold shellX
  ring

theorem shiftedDerivative_operator (u : CompactRadialProfile) (v : ℝ) :
    continuousMultiplier volume (shellComposition d
      (translateContinuous (compactSmoothDirectional u.scalarComplex
        u.scalarComplex_smooth u.scalarComplex_compact 1) 1 v)) =
          (u.derivative.symbol v).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change fderiv ℝ u.scalarComplex (shellX d 0 ξ + v * 1) 1 =
    (↑(deriv u.profile (shellX d v ξ)) : ℂ)
  rw [u.scalarComplex_directional]
  congr 2
  unfold shellX
  ring

theorem hasDerivAt_shiftedSymbol (u : CompactRadialProfile) (v : ℝ) :
    HasDerivAt (fun w => (u.symbol (d := d) w).operator volume)
      ((u.derivative.symbol v).operator volume) v := by
  have h := hasDerivAt_translateCompactSmooth u.scalarComplex
    u.scalarComplex_smooth u.scalarComplex_compact (1 : ℝ) v
  have hc := ((shellComposition d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt v h
  have hm := ((continuousMultiplier (volume : Measure (Point d))).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt v hc
  change HasDerivAt
    (fun w => continuousMultiplier volume (shellComposition d
      (translateContinuous
        (compactSmoothBounded u.scalarComplex u.scalarComplex_smooth.continuous
          u.scalarComplex_compact) 1 w)))
    (continuousMultiplier volume (shellComposition d
      (translateContinuous (compactSmoothDirectional u.scalarComplex
        u.scalarComplex_smooth u.scalarComplex_compact 1) 1 v))) v at hm
  simpa only [u.shiftedScalar_operator, u.shiftedDerivative_operator] using hm

end CompactRadialProfile

end HighDimensionalNeumannPolya
