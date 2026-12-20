module

public import HighDimensionalNeumannPolya.FinitePrincipalTraceLog
public import HighDimensionalNeumannPolya.FixedFiniteBlockDeterminant
public import HighDimensionalNeumannPolya.FiniteSpectralScaling
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
The real part of the actual finite nuclear logarithm is the logarithm
of the norm of the actual determinant in any basis. Primary dimensions
are the characteristic polynomial root multiplicities, including all
nilpotent Jordan parts.
-/

@[expose] public noncomputable section

open Module Module.End
open scoped Classical

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CompleteSpace H] in
theorem finiteBasisMatrix_one_sub_det_eq_prod (b : Basis ι ℂ H) (A : H →L[ℂ] H) :
    (finiteBasisMatrix b (1 - A)).det =
      ∏ μ : Module.End.Eigenvalues A.toLinearMap,
        (1 - μ.val) ^ finrank ℂ (Module.End.maxGenEigenspace A.toLinearMap μ.val) := by
  have he : (finiteBasisMatrix b (1 - A)).det = A.toLinearMap.charpoly.eval 1 := by
    simp only [finiteBasisMatrix, LinearMap.det_toMatrix, LinearMap.eval_charpoly,
      map_one, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one]
  rw [he, (IsAlgClosed.splits A.toLinearMap.charpoly).eval_eq_prod_roots_of_monic
    A.toLinearMap.charpoly_monic, Finset.prod_multiset_map_count]
  symm
  apply Finset.prod_bij (fun μ _ => μ.val)
  · intro μ _
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
      A.toLinearMap.charpoly_monic.ne_zero).mpr
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp μ.property))
  · intro μ _ ν _ h
    exact Subtype.ext h
  · intro μ hμ
    exact ⟨⟨μ, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots A.toLinearMap.charpoly_monic.ne_zero).mp
        (Multiset.mem_toFinset.mp hμ))⟩, Finset.mem_univ _, rfl⟩
  · intro μ _
    rw [Polynomial.count_roots, LinearMap.finrank_maxGenEigenspace_eq]

namespace TraceOperator

theorem finite_trace_logOneSub_re_eq_logNorm_det
    (b : Basis ι ℂ H) (A : TraceOperator H H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A.operator)) :
    (operatorTrace (logOneSub A).operator).re =
      Real.log ‖(finiteBasisMatrix b (1 - A.operator)).det‖ := by
  have hn (μ : Module.End.Eigenvalues A.operator.toLinearMap) : 1 - μ.val ≠ 0 := by
    simpa only [Complex.ofReal_one, one_mul] using
      Complex.slitPlane_ne_zero (one_sub_scalar_mem_slitPlane
        (finiteEigenvalue_noPositiveRealValue A.operator hA μ)
        (by norm_num : (0 : ℝ) ≤ 1))
  rw [finite_trace_logOneSub_of_positive_resolvents A hA,
    finiteBasisMatrix_one_sub_det_eq_prod]
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.log_re, norm_prod, norm_pow]
  rw [Real.log_prod (fun μ _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn μ)))]
  simp only [Real.log_pow]

theorem finite_trace_spectralLog_re_eq_logNorm_det
    (b : Basis ι ℂ H) (A : TraceOperator H H) {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    (operatorTrace (spectralLog A Λ).operator).re =
      Real.log ‖(finiteBasisMatrix b (1 - (Λ⁻¹ : ℂ) • A.operator)).det‖ := by
  apply finite_trace_logOneSub_re_eq_logNorm_det b ((Λ⁻¹ : ℂ) • A)
  simpa only [operator_smul, Complex.ofReal_inv] using
    positive_resolvents_real_smul A.operator hA (inv_pos.mpr hΛ)

theorem finite_trace_logOneSub_abs_im_le (A : TraceOperator H H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A.operator)) :
    |(operatorTrace (logOneSub A).operator).im| ≤ (finrank ℂ H : ℝ) * Real.pi := by
  rw [finite_trace_logOneSub_of_positive_resolvents A hA]
  simp only [Complex.im_sum, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, add_zero]
  calc
    _ ≤ ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        |(finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) *
          (Complex.log (1 - μ.val)).im| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) *
          Real.pi := by
      apply Finset.sum_le_sum
      intro μ _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Complex.log_im]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      have he : ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
          (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) =
            (finrank ℂ H : ℝ) := by
        exact_mod_cast sum_primary_finrank A.operator.toLinearMap
      rw [he]

theorem finite_trace_spectralLog_abs_im_le
    (A : TraceOperator H H) {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    |(operatorTrace (spectralLog A Λ).operator).im| ≤
      (finrank ℂ H : ℝ) * Real.pi := by
  exact finite_trace_logOneSub_abs_im_le ((Λ⁻¹ : ℂ) • A)
    (by simpa only [operator_smul, Complex.ofReal_inv] using
      positive_resolvents_real_smul A.operator hA (inv_pos.mpr hΛ))

theorem finite_trace_spectralLog_norm_le
    (b : Basis ι ℂ H) (A : TraceOperator H H) {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    ‖operatorTrace (spectralLog A Λ).operator‖ ≤
      |Real.log ‖(finiteBasisMatrix b (1 - (Λ⁻¹ : ℂ) • A.operator)).det‖| +
        (finrank ℂ H : ℝ) * Real.pi := by
  have hi := finite_trace_spectralLog_abs_im_le A hΛ hA
  calc
    _ ≤ |(operatorTrace (spectralLog A Λ).operator).re| +
      |(operatorTrace (spectralLog A Λ).operator).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by
      rw [finite_trace_spectralLog_re_eq_logNorm_det b A hΛ hA]
      exact add_le_add le_rfl hi

end TraceOperator

end HighDimensionalNeumannPolya
