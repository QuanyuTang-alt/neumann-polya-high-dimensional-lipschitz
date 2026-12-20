module

public import HighDimensionalNeumannPolya.AngularEdge
public import HighDimensionalNeumannPolya.IndicatorSpectrum

/-! Actual physical momentum directions and the shell displacement identity. -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem physicalMomentum_add (ξ v : Point d) :
    ComplexNeumann.physicalMomentum (ξ + v) =
      ComplexNeumann.physicalMomentum ξ + ComplexNeumann.physicalMomentum v := by
  unfold ComplexNeumann.physicalMomentum
  exact smul_add _ _ _

theorem norm_physicalMomentum_eq_length (v : Point d) :
    ‖ComplexNeumann.physicalMomentum v‖ = momentumLength v := by
  rw [ComplexNeumann.norm_physicalMomentum, momentumLength]

def momentumDirection (v : Point d) : Point d :=
  (momentumLength v)⁻¹ • ComplexNeumann.physicalMomentum v

theorem norm_momentumDirection {v : Point d} (hv : 0 < momentumLength v) :
    ‖momentumDirection v‖ = 1 := by
  rw [momentumDirection, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hv, norm_physicalMomentum_eq_length, inv_mul_cancel₀ hv.ne']

theorem momentum_smul_direction {v : Point d} (hv : 0 < momentumLength v) :
    momentumLength v • momentumDirection v = ComplexNeumann.physicalMomentum v := by
  rw [momentumDirection, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]

theorem shellX_displacement (t : ℝ) (ξ v : Point d) :
    shellX d t ξ - shellX d t (ξ + v) =
      2 * ⟪ComplexNeumann.physicalMomentum ξ, ComplexNeumann.physicalMomentum v⟫_ℝ +
        momentumLength v ^ 2 := by
  unfold shellX
  rw [physicalMomentum_add, norm_add_sq_real, norm_physicalMomentum_eq_length v]
  ring

theorem shellX_displacement_direction (t : ℝ) (ξ : Point d)
    {v : Point d} (hv : 0 < momentumLength v) :
    shellX d t ξ - shellX d t (ξ + v) =
      2 * momentumLength v *
        ⟪ComplexNeumann.physicalMomentum ξ, momentumDirection v⟫_ℝ +
          momentumLength v ^ 2 := by
  have hi :
      ⟪ComplexNeumann.physicalMomentum ξ, ComplexNeumann.physicalMomentum v⟫_ℝ =
        momentumLength v * ⟪ComplexNeumann.physicalMomentum ξ, momentumDirection v⟫_ℝ := by
    rw [← momentum_smul_direction hv, real_inner_smul_right]
  rw [shellX_displacement, hi]
  ring

theorem edgeMinimum_shellX_le (t : ℝ) (ξ : Point d) {v : Point d}
    (hv : 0 < momentumLength v) (hv1 : momentumLength v ≤ 1)
    (hx : 0 < shellX d t ξ) :
    edgeMinimum (shellX d t ξ - shellX d t (ξ + v)) (shellX d t ξ) ≤
      (8 * ⟪ComplexNeumann.physicalMomentum ξ, momentumDirection v⟫_ℝ ^ 2 + 2) *
        edgeMinimum (momentumLength v) (shellX d t ξ) := by
  rw [shellX_displacement_direction t ξ hv]
  exact edgeMinimum_angular_le hx hv hv1 _

end HighDimensionalNeumannPolya
