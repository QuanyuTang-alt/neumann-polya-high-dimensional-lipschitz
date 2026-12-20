module

public import HighDimensionalNeumannPolya.AverageCap
public import HighDimensionalNeumannPolya.SchurRankBound

/-! Removing a self-adjoint interaction in expectation. Both boundary
conventions are admitted for the perturbed form. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P] {μ : Measure P}
  {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem averaged_schur (q : Bool) {A : P → H →L[ℂ] H} (C : K →L[ℂ] H) {J : K →L[ℂ] K}
    (ha : ∀ x, IsSelfAdjoint (A x)) (hu : ∀ᵐ x ∂μ, IsUnit (A x))
    (hj : IsSelfAdjoint J) (hj' : J * J = 1) {T u v : ℝ} (ht : 1 ≤ T)
    (hc : AverageCut μ (fun x => compressedResolvent (A x) C) T u)
    (hl : AverageCap μ (fun x =>
      compressedResolvent (A x) C * J * compressedResolvent (A x) C) v) :
    (∫ x, |(finiteMatrixNegativeCountWithInclusion q
        (A x - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount (A x)| ∂μ) ≤
          u + T^2 * v := by
  obtain ⟨w,hi,hw,hcut⟩ := hc
  obtain ⟨z,hk,hz,hcap⟩ := hl
  have hJ : J * J = (⊤ : Submodule ℂ K).starProjection := by
    rw [hj']
    ext x
    exact (Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ K))).symm
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hi.add (hk.const_mul (T^2))) ?_).trans ?_
  · filter_upwards [hu,hcut,hcap] with x hx h₁ h₂
    exact (capNorm_schur_count q C (ha x) hj hx _ hJ ht).trans
      (add_le_add (h₁.count (compressedResolvent_selfAdjoint (ha x) C) (zero_le_one.trans ht))
        (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)))
  rw [integral_add' hi (hk.const_mul _),integral_const_mul]
  exact add_le_add hw (mul_le_mul_of_nonneg_left hz (sq_nonneg _))

end HighDimensionalNeumannPolya
