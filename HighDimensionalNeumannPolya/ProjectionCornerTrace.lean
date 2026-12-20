module

public import HighDimensionalNeumannPolya.ProjectionCornerCalculus
public import HighDimensionalNeumannPolya.ActualSmoothTraceExpansion

/-!
The cyclic scalar Taylor estimate on an orthogonal projection corner.
The free generator need only be Hilbert--Schmidt after localization;
the error constant is independent of its operator norm.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

def smoothTraceFourierConstant (f : ℝ → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv (deriv f)) u‖)

theorem smoothTraceFourierConstant_nonneg (f : ℝ → ℂ) :
    0 ≤ smoothTraceFourierConstant f :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem traceNorm_projection_compression_le {T P : H →L[ℂ] H}
    (hT : IsTraceClass T) (hnP : ‖P‖ ≤ 1) :
    traceNorm (P * T * P) ≤ traceNorm T := by
  calc
    _ ≤ ‖P‖ * traceNorm (P * T) :=
      traceNorm_comp_right_le (hT.comp_left P) P
    _ ≤ 1 * (1 * traceNorm T) :=
      mul_le_mul hnP
        ((traceNorm_comp_left_le hT P).trans
          (mul_le_mul_of_nonneg_right hnP ENNReal.toReal_nonneg))
        ENNReal.toReal_nonneg zero_le_one
    _ = _ := by ring

omit [SeparableSpace H] in
theorem operatorTrace_projection_compression_norm_le (T : TraceOperator H H)
    {P : H →L[ℂ] H} (hnP : ‖P‖ ≤ 1) :
    ‖operatorTrace (P * T.operator * P)‖ ≤ ‖T‖ :=
  (norm_operatorTrace_le_traceNorm ((T.traceClass.comp_left P).comp_right P)).trans
    (traceNorm_projection_compression_le T.traceClass hnP)

theorem smoothTest_compressed_taylor_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A E P : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hEsa : IsSelfAdjoint E)
    (hP : IsSelfAdjoint P) (hPP : P * P = P) (hnP : ‖P‖ ≤ 1)
    (hAP : IsHilbertSchmidt (A * P)) (hE : IsHilbertSchmidt E)
    (hC : IsHilbertSchmidt (A * P - P * A)) :
    IsTraceClass (P * (cfc (fun z : ℂ => f z.re) (A + E) -
      cfc (fun z : ℂ => f z.re) A) * P) ∧
      IsTraceClass (P * cfc (fun z : ℂ => deriv f z.re) A * E * P) ∧
      ‖operatorTrace (P * (cfc (fun z : ℂ => f z.re) (A + E) -
        cfc (fun z : ℂ => f z.re) A) * P) -
        operatorTrace (P * cfc (fun z : ℂ => deriv f z.re) A * E * P)‖ ≤
          smoothTraceFourierConstant f *
            (hilbertSchmidtNorm (A * P - P * A) * hilbertSchmidtNorm E +
              hilbertSchmidtNorm E ^ 2) / 2 := by
  refine ⟨smoothTest_compressed_difference_isTraceClass hf hcomp hf₀ hf'
    hA hEsa hP hAP hE,
    smoothCompressedLinear_isTraceClass hf hcomp hf' hA hP hAP hE, ?_⟩
  rw [operatorTrace_smoothTest_compressed hf hcomp hf₀ hf' hA hEsa hP hPP hAP hE hC]
  rw [show ∀ a b c : ℂ, a + b + c - a = b + c by intros; abel]
  apply (norm_add_le _ _).trans
  have h₁ := smoothTest_commutator_trace_bound hf hcomp hA hC hE
  have h₂ := (operatorTrace_projection_compression_norm_le
      (weightedWaveRemainder (smoothTestFourierWeight hf hcomp) A E hE) hnP).trans
    (weightedWaveRemainder_norm_le (smoothTestFourierWeight_integrable hf hcomp) hA hEsa hE)
  rw [smoothTestFourierWeight_norm_integral hf hcomp, ← hilbertSchmidtNorm_sq E] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by dsimp only [smoothTraceFourierConstant]; ring)

theorem projectionCorner_smooth_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {P b : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hnP : ‖P‖ ≤ 1) (hb : IsSelfAdjoint b)
    (hbP : IsHilbertSchmidt (b * P)) (hC : IsHilbertSchmidt (b * P - P * b)) :
    IsTraceClass (cfc (fun z : ℂ => f z.re) (projectionCorner P b) -
      P * cfc (fun z : ℂ => f z.re) b * P) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) (projectionCorner P b) -
        P * cfc (fun z : ℂ => f z.re) b * P)‖ ≤
          4 * smoothTraceFourierConstant f * hilbertSchmidtNorm (b * P - P * b) ^ 2 := by
  let O := projectionOffDiagonal P b
  have hO := projectionOffDiagonal_control hPP hnP hC
  have hOsa := projectionOffDiagonal_selfAdjoint hP hb
  have he : b + -O = projectionDiagonal P b := by
    have h := projectionDiagonal_add_offDiagonal P b
    change projectionDiagonal P b + O = b at h
    simpa only [sub_eq_add_neg] using (eq_sub_iff_add_eq.mpr h).symm
  have ht := smoothTest_compressed_taylor_bound hf hcomp hf₀ hf' hb hOsa.neg hP hPP hnP
    hbP hO.1.neg hC
  have hD :
      P * (cfc (fun z : ℂ => f z.re) (b + -O) -
        cfc (fun z : ℂ => f z.re) b) * P =
      cfc (fun z : ℂ => f z.re) (projectionCorner P b) -
        P * cfc (fun z : ℂ => f z.re) b * P := by
    rw [he, mul_sub, sub_mul, ← smoothCfc_projectionCorner hf hcomp hf₀ hP hPP hb]
  rw [hD] at ht
  have hfderiv := (contDiff_infty_iff_deriv.mp hf).2
  have hg := smoothCfc_intertwiner_control hfderiv hcomp.deriv hf' hb hb P hC
  have hnO : hilbertSchmidtNorm (-O) ≤ 2 * hilbertSchmidtNorm (b * P - P * b) := by
    rw [hilbertSchmidtNorm_neg]
    exact hO.2
  have hlinear :
      P * cfc (fun z : ℂ => deriv f z.re) b * -O * P =
        -crossChannelProduct P (cfc (fun z : ℂ => deriv f z.re) b) b := by
    have hOP : O * P = (1 - P) * b * P := by
      have hPQ : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
      simp only [O, projectionOffDiagonal, add_mul, mul_assoc, hPQ, hPP,
        mul_zero, zero_add]
    rw [mul_neg, neg_mul, mul_assoc _ O P, hOP]
    simp only [crossChannelProduct, mul_assoc]
  have hl := crossChannelProduct_trace_norm_le hPP hnP hg.1 hC
  have hneg {X : H →L[ℂ] H} (hX : IsTraceClass X) :
      operatorTrace (-X) = -operatorTrace X := by
    let T : TraceOperator H H := ⟨X, hX⟩
    exact (TraceOperator.trace (H := H)).map_neg T
  have hln : ‖operatorTrace
      (P * cfc (fun z : ℂ => deriv f z.re) b * -O * P)‖ ≤
        smoothTraceFourierConstant f * hilbertSchmidtNorm (b * P - P * b) ^ 2 := by
    rw [hlinear, hneg
      (crossChannelProduct_isTraceClass hPP hg.1 hC), norm_neg]
    exact (hl.trans (mul_le_mul_of_nonneg_right hg.2 (hilbertSchmidtNorm_nonneg _))).trans_eq
      (by dsimp only [smoothTraceFourierConstant]; ring)
  refine ⟨ht.1, ?_⟩
  have htri := norm_add_le
    (operatorTrace (cfc (fun z : ℂ => f z.re) (projectionCorner P b) -
      P * cfc (fun z : ℂ => f z.re) b * P) -
      operatorTrace (P * cfc (fun z : ℂ => deriv f z.re) b * -O * P))
    (operatorTrace (P * cfc (fun z : ℂ => deriv f z.re) b * -O * P))
  rw [sub_add_cancel] at htri
  apply (htri.trans (add_le_add ht.2.2 hln)).trans
  have hn := hilbertSchmidtNorm_nonneg (b * P - P * b)
  have he0 := hilbertSchmidtNorm_nonneg (-O)
  have hK := smoothTraceFourierConstant_nonneg f
  nlinarith only [mul_le_mul_of_nonneg_left hnO hn,
    pow_le_pow_left₀ he0 hnO 2, hK]

end HighDimensionalNeumannPolya
