module

public import HighDimensionalNeumannPolya.WeakCompression
public import HighDimensionalNeumannPolya.TestTraceExpansion

/-! Trace-class stability of the one-row estimate, used to restore the
uniformly positive part of a free diagonal. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {X Y : K →L[ℂ] K} {a : ℝ}

theorem signedDampedResolvent_sub (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (ha : 0 ≤ a) (σ : ℝ) :
    signedDampedResolvent X a σ - signedDampedResolvent Y a σ =
      (a:ℂ) • (Ring.inverse (signedDampedDenominator X a σ) *
        (X-Y) * Ring.inverse (signedDampedDenominator Y a σ)) := by
  have hu := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hx ha (σ:=σ)).1
  have hv := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hy ha (σ:=σ)).1
  have hc : signedDampedDenominator X a σ * X = X * signedDampedDenominator X a σ := by
    rw [signedDampedDenominator,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
  unfold signedDampedResolvent
  rw [← smul_sub]
  congr 1
  apply hu.mul_left_cancel
  apply hv.mul_right_cancel
  rw [mul_sub, ← mul_assoc, hc, mul_assoc X, Ring.mul_inverse_cancel _ hu, mul_one,
    sub_mul, mul_assoc (signedDampedDenominator X a σ), mul_assoc Y,
    Ring.inverse_mul_cancel _ hv, mul_one, mul_assoc _ _ (signedDampedDenominator Y a σ),
    mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hv, mul_one,
    ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  rw [signedDampedDenominator, signedDampedDenominator, mul_add, add_mul, mul_one,one_mul,
    mul_smul_comm,smul_mul_assoc]
  abel

variable [FiniteDimensional ℂ K]

theorem signedDampedResolvent_trace_sub (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (ha : 0 ≤ a) (σ : ℝ) :
    ‖finiteOperatorTrace (signedDampedResolvent X a σ - signedDampedResolvent Y a σ)‖ ≤
      a * traceNorm (X-Y) := by
  have hu := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hx ha (σ:=σ)).2
  have hv := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hy ha (σ:=σ)).2
  rw [signedDampedResolvent_sub hx hy ha, map_smul, norm_smul,Complex.norm_real,
    Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [finiteOperatorTrace_apply]
  refine (norm_operatorTrace_le_traceNorm (isTraceClass_of_finiteDimensional_domain _)).trans ?_
  simp only [ContinuousLinearMap.mul_def]
  refine (traceNorm_comp_right_le (isTraceClass_of_finiteDimensional_domain _) _).trans
    ((mul_le_of_le_one_left ENNReal.toReal_nonneg hv).trans ?_)
  exact (traceNorm_comp_left_le (isTraceClass_of_finiteDimensional_domain _) _).trans
    (mul_le_of_le_one_left ENNReal.toReal_nonneg hu)

theorem stripTrace_sub_le (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) (ha : 0 ≤ a) :
    stripTrace X a - stripTrace Y a ≤ a * traceNorm (X-Y) := by
  unfold stripTrace
  rw [← Complex.sub_re, ← finiteOperatorTrace_apply, ← finiteOperatorTrace_apply,
    ← map_sub, compressedPositiveResolvent_two_sign_formula hx ha,
    compressedPositiveResolvent_two_sign_formula hy ha, ← smul_sub,
    sub_sub_sub_comm, map_smul, map_sub]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_smul,norm_inv,norm_mul,Complex.norm_I,mul_one]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (signedDampedResolvent_trace_sub hx hy ha (-1))
      (signedDampedResolvent_trace_sub hx hy ha 1))) (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)).trans_eq ?_
  ring

end HighDimensionalNeumannPolya
