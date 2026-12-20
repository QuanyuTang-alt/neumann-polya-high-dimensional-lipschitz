module

public import HighDimensionalNeumannPolya.CompressedResolventPushThrough

/-!
Self-adjointness of the actual real compression and boundedness of both
signed damped resolvents. The inverse in the compression is the ring
inverse, including at singular real parameters.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

theorem compressedResolvent_selfAdjoint {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (C : K →L[ℂ] H) :
    IsSelfAdjoint (compressedResolvent A C) := by
  change (compressedResolvent A C).adjoint = compressedResolvent A C
  have hi : (Ring.inverse A).adjoint = Ring.inverse A := hA.ringInverse
  simp only [compressedResolvent, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hi, ContinuousLinearMap.comp_assoc]

theorem signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le
    {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {a σ : ℝ} (ha : 0 ≤ a) :
    IsUnit (signedDampedDenominator L a σ) ∧
      ‖Ring.inverse (signedDampedDenominator L a σ)‖ ≤ 1 :=
  signedDampedDenominator_isUnit_inverse_norm_le L ha (fun w => by
    rw [selfAdjoint_inner_im_zero L hL w, mul_zero])

theorem signedDampedResolvent_selfAdjoint_norm_le_two
    {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : |σ| = 1) :
    ‖signedDampedResolvent L a σ‖ ≤ 2 :=
  signedDampedResolvent_norm_le_two L ha hσ (fun w => by
    rw [selfAdjoint_inner_im_zero L hL w, mul_zero])

theorem compressedResolvent_real_signed_bound
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (C : K →L[ℂ] H)
    {a σ : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1) :
    IsSelfAdjoint (compressedResolvent A C) ∧
      IsUnit (signedDampedDenominator (compressedResolvent A C) a σ) ∧
      ‖Ring.inverse (signedDampedDenominator (compressedResolvent A C) a σ)‖ ≤ 1 ∧
      ‖signedDampedResolvent (compressedResolvent A C) a σ‖ ≤ 2 := by
  have hL := compressedResolvent_selfAdjoint hA C
  have hD := signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha (σ := σ)
  exact ⟨hL, hD.1, hD.2, signedDampedResolvent_selfAdjoint_norm_le_two hL ha hσ⟩

end HighDimensionalNeumannPolya
