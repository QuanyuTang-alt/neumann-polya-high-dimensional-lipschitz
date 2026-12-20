module

public import HighDimensionalNeumannPolya.WeightedSandwichResolvent
public import HighDimensionalNeumannPolya.PrincipalTraceLogEigenvector

/-!
Positive-real-part eigenvalues of an analytic denominator sandwich lie
strictly below the real axis. The two factors are the same inverse
denominator, rather than adjoints. The sign comes from the numerical
range of the square of the denominator.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem denominatorSandwich_eigenvalue_im_neg (D Z : H →L[ℂ] H)
    (hD : IsUnit D) (hZ : IsSelfAdjoint Z)
    (hre : ∀ w : H, w ≠ 0 → 0 < (⟪w, (D * D) w⟫_ℂ).re)
    (him : ∀ w : H, w ≠ 0 → 0 < (⟪w, (D * D) w⟫_ℂ).im)
    {z : ℂ} {f : H} (hf : f ≠ 0)
    (heigen : (Ring.inverse D * Z * Ring.inverse D) f = z • f)
    (hzre : 0 < z.re) : z.im < 0 := by
  let w := Ring.inverse D f
  have hDw : D w = f := by
    have h := congrArg (fun T : H →L[ℂ] H => T f) (Ring.mul_inverse_cancel D hD)
    exact h
  have hw : w ≠ 0 := by
    intro hw0
    rw [hw0, map_zero] at hDw
    exact hf hDw.symm
  have hZeq : Z w = z • ((D * D) w) := by
    have h := congrArg D heigen
    change D (Ring.inverse D (Z w)) = D (z • f) at h
    have hleft : D (Ring.inverse D (Z w)) = Z w :=
      congrArg (fun T : H →L[ℂ] H => T (Z w)) (Ring.mul_inverse_cancel D hD)
    rw [hleft, map_smul, ← hDw] at h
    exact h
  have hz : (⟪w, Z w⟫_ℂ).im = 0 := by
    have h := hZ.isSymmetric w w
    have hh : (starRingEnd ℂ) (⟪w, Z w⟫_ℂ) = ⟪w, Z w⟫_ℂ := by
      rw [inner_conj_symm]
      exact h
    have hi := congrArg Complex.im hh
    simp only [Complex.conj_im] at hi
    linarith
  rw [hZeq, inner_smul_right, Complex.mul_im] at hz
  have hr := hre w hw
  have hi := him w hw
  have hp := mul_pos hzre hi
  by_contra h
  have hn := mul_nonneg (le_of_not_gt h) hr.le
  nlinarith only [hz, hp, hn]

end HighDimensionalNeumannPolya
