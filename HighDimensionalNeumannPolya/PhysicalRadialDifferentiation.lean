module

public import HighDimensionalNeumannPolya.CompactMomentumWeights

/-!
Exact derivatives of radial multipliers in the manuscript's physical
momentum convention. Translation in frequency by e corresponds to
translation in physical momentum by 2πe.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalCoordinateDirection (j : Fin d) : Point d :=
  momentumToFrequency (EuclideanSpace.single j 1)

theorem physicalMomentum_coordinateDirection_vector (j : Fin d) :
    physicalMomentum (physicalCoordinateDirection j) = EuclideanSpace.single j 1 :=
  physicalMomentum_momentumToFrequency _

@[simp] theorem physicalMomentum_coordinateDirection (j : Fin d) :
    physicalMomentum (physicalCoordinateDirection j) j = 1 := by
  unfold physicalCoordinateDirection
  rw [physicalMomentum_momentumToFrequency]
  simp only [PiLp.single_apply, ite_true]

theorem shellX_fderiv_apply (v : ℝ) (ξ e : Point d) :
    fderiv ℝ (shellX d v) ξ e = -2 * ⟪physicalMomentum ξ, physicalMomentum e⟫_ℝ := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) ξ).const_smul (2 * Real.pi)
  have hs := (hasFDerivAt_const ((d : ℝ) / 2 + v) ξ).sub hp.norm_sq
  change HasFDerivAt (shellX d v) _ ξ at hs
  rw [hs.fderiv]
  simp only [zero_sub, neg_apply, Pi.smul_apply, id_eq, two_smul]
  change -(⟪physicalMomentum ξ, physicalMomentum e⟫_ℝ +
      ⟪physicalMomentum ξ, physicalMomentum e⟫_ℝ) =
    -2 * ⟪physicalMomentum ξ, physicalMomentum e⟫_ℝ
  ring

namespace CompactRadialProfile

theorem hasDerivAt_scalarComplex (u : CompactRadialProfile) (x : ℝ) :
    HasDerivAt u.scalarComplex (↑(deriv u.profile x) : ℂ) x := by
  have h := (u.scalarComplex_smooth.differentiable (by simp) x).hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, u.scalarComplex_directional] at h
  exact h

theorem momentumDirectionalSymbol_eq (u : CompactRadialProfile)
    (v : ℝ) (ξ e : Point d) :
    (u.momentumDirectionalSymbol v e).symbol ξ =
      (↑(-2 * ⟪physicalMomentum ξ, physicalMomentum e⟫_ℝ) : ℂ) *
        (u.derivative.symbol v).symbol ξ := by
  have hsc : ContDiff ℝ ∞ (shellX d v) :=
    contDiff_const.sub ((contDiff_id.const_smul (2 * Real.pi)).norm_sq ℝ)
  have hs := hsc.differentiable (by simp) ξ
  have h := (u.hasDerivAt_scalarComplex (shellX d v ξ)).hasFDerivAt.comp ξ hs.hasFDerivAt
  change HasFDerivAt (u.momentumFunction v) _ ξ at h
  change fderiv ℝ (u.momentumFunction v) ξ e = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, shellX_fderiv_apply, Complex.real_smul]
  rfl

theorem ofRadial_directionalSymbol_eq (u : CompactRadialProfile)
    (v : ℝ) (ξ e : Point d) :
    ((CompactMomentumWeight.ofRadial (d := d) u v).directionalSymbol e).symbol ξ =
      (↑(-2 * ⟪physicalMomentum ξ, physicalMomentum e⟫_ℝ) : ℂ) *
        (u.derivative.symbol v).symbol ξ :=
  u.momentumDirectionalSymbol_eq v ξ e

theorem ofRadial_coordinate_directional_operator (u : CompactRadialProfile)
    (v : ℝ) (j : Fin d) :
    ((CompactMomentumWeight.ofRadial u v).directionalSymbol
      (physicalCoordinateDirection j)).operator volume =
      (-2 : ℂ) • ((CompactMomentumWeight.ofRadial u.derivative v).coordinate j).symbol.operator
        volume := by
  rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← boundedSymbolRealScale_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rw [u.ofRadial_directionalSymbol_eq, physicalMomentum_coordinateDirection_vector]
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  change (↑(-2 * physicalMomentum ξ j) : ℂ) * (u.derivative.symbol v).symbol ξ =
    (↑(-2 : ℝ) : ℂ) *
      ((physicalMomentum ξ j : ℂ) * (u.derivative.symbol v).symbol ξ)
  rw [Complex.ofReal_mul, mul_assoc]

end CompactRadialProfile

end HighDimensionalNeumannPolya
