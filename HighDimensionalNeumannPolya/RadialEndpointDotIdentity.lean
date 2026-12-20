module

public import HighDimensionalNeumannPolya.FiniteBoundedSymbols
public import HighDimensionalNeumannPolya.SourceRadialCoordinateIdentity

/-!
Exact conversion of physical coordinate dot products between two
compact radial endpoints to radial corrections and a squared
displacement commutator. The middle operator is left unchanged.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def CompactRadialProfile.timesArgument (u : CompactRadialProfile) : CompactRadialProfile where
  profile x := x * u.profile x
  smooth := contDiff_id.mul u.smooth
  compact := u.compact.mul_left

def radialCoordinateOperator (u : CompactRadialProfile) (v : ℝ) (j : Fin d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ((CompactMomentumWeight.ofRadial u v).coordinate j).symbol.operator volume

def radialCoordinateSquareOperator (u : CompactRadialProfile) (v : ℝ) (j : Fin d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (((CompactMomentumWeight.ofRadial u v).coordinate j).coordinate j).symbol.operator volume

theorem radialCoordinateSquareOperator_sum (u : CompactRadialProfile) (v : ℝ) :
    ∑ j : Fin d, radialCoordinateSquareOperator u v j =
      (↑((d : ℝ) / 2 + v) : ℂ) • (u.symbol v).operator volume -
        (u.timesArgument.symbol v).operator volume := by
  unfold radialCoordinateSquareOperator
  rw [← finiteBoundedSymbol_operator, ← boundedSymbolRealScale_operator,
    ← boundedSymbolSub_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  have hn : (∑ j : Fin d, (physicalMomentum ξ j : ℂ) ^ 2) =
      (↑(‖physicalMomentum ξ‖ ^ 2) : ℂ) := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum]
    congr 1
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change (∑ j : Fin d, (physicalMomentum ξ j : ℂ) *
      ((physicalMomentum ξ j : ℂ) * (u.symbol v).symbol ξ)) =
    (↑((d : ℝ) / 2 + v) : ℂ) * (u.symbol v).symbol ξ -
      (↑(shellX d v ξ * u.profile (shellX d v ξ)) : ℂ)
  simp only [← mul_assoc, ← pow_two, ← Finset.sum_mul, hn, Complex.ofReal_mul]
  change (↑(‖physicalMomentum ξ‖ ^ 2) : ℂ) * (u.profile (shellX d v ξ) : ℂ) =
    (↑((d : ℝ) / 2 + v) : ℂ) * (u.profile (shellX d v ξ) : ℂ) -
      (((d : ℝ) / 2 + v - ‖physicalMomentum ξ‖ ^ 2 : ℝ) : ℂ) *
        (u.profile (shellX d v ξ) : ℂ)
  rw [Complex.ofReal_sub]
  ring

theorem radialCoordinateOperator_shell (u : CompactRadialProfile) {v t : ℝ}
    (hu : v + u.radius ≤ t) (j : Fin d) :
    radialCoordinateOperator u v j =
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).operator volume *
        (u.symbol v).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalMomentum ξ j : ℂ) * (u.symbol v).symbol ξ =
    (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ *
      (u.symbol v).symbol ξ
  by_cases hx : 0 ≤ shellX d t ξ
  · have hf : 0 ≤ frozenXSymbol 0 ((d : ℝ) / 2) t ξ := by
      rwa [frozenXSymbol_zero_eq_shellX]
    rw [show (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ =
      (physicalMomentum ξ j : ℂ) by
        exact shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos 0 t ξ hf)]
  · have hz := u.symbol_supported hu ξ (lt_of_not_ge hx)
    change (physicalMomentum ξ j : ℂ) * (u.symbol v).symbol ξ =
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ *
        (u.symbol v).symbol ξ
    rw [hz, mul_zero, mul_zero]

theorem radialCoordinateSquareOperator_shell (u : CompactRadialProfile) {v t : ℝ}
    (hu : v + u.radius ≤ t) (j : Fin d) :
    radialCoordinateSquareOperator u v j =
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).operator volume *
        (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).operator volume *
          (u.symbol v).operator volume := by
  rw [← boundedSymbolMul_operator, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalMomentum ξ j : ℂ) * ((physicalMomentum ξ j : ℂ) * (u.symbol v).symbol ξ) =
    ((shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ *
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ) *
        (u.symbol v).symbol ξ
  by_cases hx : 0 ≤ shellX d t ξ
  · have hf : 0 ≤ frozenXSymbol 0 ((d : ℝ) / 2) t ξ := by
      rwa [frozenXSymbol_zero_eq_shellX]
    rw [show (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ =
      (physicalMomentum ξ j : ℂ) by
        exact shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos 0 t ξ hf)]
    change (physicalMomentum ξ j : ℂ) * ((physicalMomentum ξ j : ℂ) * (u.symbol v).symbol ξ) =
      ((physicalMomentum ξ j : ℂ) * (physicalMomentum ξ j : ℂ)) * (u.symbol v).symbol ξ
    exact (mul_assoc _ _ _).symm
  · have hz := u.symbol_supported hu ξ (lt_of_not_ge hx)
    change (physicalMomentum ξ j : ℂ) * ((physicalMomentum ξ j : ℂ) * (u.symbol v).symbol ξ) =
      ((shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ *
        (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).symbol ξ) *
          (u.symbol v).symbol ξ
    rw [hz, mul_zero, mul_zero, mul_zero]

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem two_coordinate_dot_sandwich (c u M w : A) (hu : Commute c u) :
    (2 : ℂ) • (c * u * M * c * w) =
      (c * c * u) * M * w + u * M * (c * c * w) -
        u * innerWordCommutator c (innerWordCommutator c M) * w := by
  have hcu : c * c * u = u * c * c := by
    calc
      _ = c * (c * u) := mul_assoc _ _ _
      _ = c * (u * c) := by rw [hu.eq]
      _ = (c * u) * c := (mul_assoc _ _ _).symm
      _ = u * c * c := by rw [hu.eq]
  rw [hcu, hu.eq]
  simp only [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, innerWordCommutator]
  noncomm_ring

end Algebra

def radialEndpointDotOperator (u w : CompactRadialProfile) (v : ℝ)
    (M : FreeL2 d →L[ℂ] FreeL2 d) : FreeL2 d →L[ℂ] FreeL2 d :=
  ∑ j : Fin d, radialCoordinateOperator u v j * M * radialCoordinateOperator w v j

def radialEndpointDisplacementOperator (u w : CompactRadialProfile) (v t : ℝ)
    (M : FreeL2 d →L[ℂ] FreeL2 d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (u.symbol v).operator volume *
    momentumDoubleCommutator (supportedMomentumShellTime (d := d) 0 t) M *
      (w.symbol v).operator volume

theorem radialEndpointDotOperator_eq (u w : CompactRadialProfile) {v t : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t)
    (M : FreeL2 d →L[ℂ] FreeL2 d) :
    (2 : ℂ) • radialEndpointDotOperator u w v M =
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) •
          ((u.symbol v).operator volume * M * (w.symbol v).operator volume) -
        (u.timesArgument.symbol v).operator volume * M * (w.symbol v).operator volume -
        (u.symbol v).operator volume * M * (w.timesArgument.symbol v).operator volume -
        radialEndpointDisplacementOperator u w v t M := by
  let c := fun j : Fin d =>
    (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) j).operator volume
  let U : FreeL2 d →L[ℂ] FreeL2 d := (u.symbol v).operator volume
  let W : FreeL2 d →L[ℂ] FreeL2 d := (w.symbol v).operator volume
  have hc (j : Fin d) : Commute (c j) U :=
    boundedSymbol_operator_mul_comm volume _ _
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl
    (fun j _ => two_coordinate_dot_sandwich (c j) U M W (hc j))
  have he :
      (2 : ℂ) • radialEndpointDotOperator u w v M =
        (∑ j : Fin d, radialCoordinateSquareOperator u v j) * M * W +
          U * M * (∑ j : Fin d, radialCoordinateSquareOperator w v j) -
            radialEndpointDisplacementOperator u w v t M := by
    unfold radialEndpointDotOperator radialEndpointDisplacementOperator momentumDoubleCommutator
    simp_rw [radialCoordinateOperator_shell u hu, radialCoordinateOperator_shell w hw,
      radialCoordinateSquareOperator_shell u hu, radialCoordinateSquareOperator_shell w hw]
    simp only [Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, multiplierCommutator, innerWordCommutator,
      ← ContinuousLinearMap.mul_def, mul_assoc] at h ⊢
    simpa only [c, U, W] using! h
  rw [he, radialCoordinateSquareOperator_sum, radialCoordinateSquareOperator_sum]
  dsimp only [U, W]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

end HighDimensionalNeumannPolya
