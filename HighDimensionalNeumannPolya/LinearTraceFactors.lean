module

public import HighDimensionalNeumannPolya.SmoothBlockTraceRegularization

/-!
Exact two-factor identities for the linear trace. All factors are
actual bounded Hilbert-space operators; finiteness of the intrinsic
Hilbert--Schmidt norm is required before taking a real norm or trace.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

theorem projection_cross_product {A : Type*} [Ring A]
    (P F M : A) (hP : P * P = P) :
    P * F * (1 - P) * M * P =
      -(P * (F * P - P * F) * (M * P - P * M) * P) := by
  have hPP (X : A) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  noncomm_ring
  simp only [hP, hPP]
  abel

theorem projection_left_factor {A : Type*} [Ring A]
    (P F b : A) (hP : P * P = P) :
    P * F * P * b * (1 - P) =
      -(P * F * (b * P - P * b) * (1 - P)) := by
  noncomm_ring
  simp only [hP]
  abel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [CompleteSpace H] [SeparableSpace H] in
theorem hilbertSchmidtNorm_mul_contraction_left {A P : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hP : ‖P‖ ≤ 1) :
    hilbertSchmidtNorm (P * A) ≤ hilbertSchmidtNorm A :=
  (hilbertSchmidtNorm_comp_left_le hA P).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hP (hilbertSchmidtNorm_nonneg A))

omit [SeparableSpace H] in
theorem hilbertSchmidtNorm_mul_contraction_right {A P : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hP : ‖P‖ ≤ 1) :
    hilbertSchmidtNorm (A * P) ≤ hilbertSchmidtNorm A :=
  (hilbertSchmidtNorm_comp_right_le hA P).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hP (hilbertSchmidtNorm_nonneg A))

def crossChannelProduct (P F M : H →L[ℂ] H) : H →L[ℂ] H :=
  P * F * (1 - P) * M * P

theorem crossChannelProduct_isTraceClass {P F M : H →L[ℂ] H}
    (hP : P * P = P)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hM : IsHilbertSchmidt (M * P - P * M)) :
    IsTraceClass (crossChannelProduct P F M) := by
  rw [crossChannelProduct, projection_cross_product P F M hP]
  simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using
    (hilbertSchmidt_mul_isTraceClass (hF.comp_left P)
    (hM.comp_right P)).neg

theorem crossChannelProduct_traceNorm_le {P F M : H →L[ℂ] H}
    (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hM : IsHilbertSchmidt (M * P - P * M)) :
    traceNorm (crossChannelProduct P F M) ≤
      hilbertSchmidtNorm (F * P - P * F) *
        hilbertSchmidtNorm (M * P - P * M) := by
  let T : TraceOperator H H :=
    ⟨(P * (F * P - P * F)) * ((M * P - P * M) * P),
      hilbertSchmidt_mul_isTraceClass (hF.comp_left P) (hM.comp_right P)⟩
  have he : crossChannelProduct P F M = -T.operator := by
    rw [crossChannelProduct, projection_cross_product P F M hP]
    simp only [T, mul_assoc]
  rw [he]
  change ‖-T‖ ≤ _
  rw [norm_neg]
  apply (traceNorm_hilbertSchmidt_mul_le (hF.comp_left P) (hM.comp_right P)).trans
  exact mul_le_mul (hilbertSchmidtNorm_mul_contraction_left hF hnP)
    (hilbertSchmidtNorm_mul_contraction_right hM hnP)
    (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)

theorem crossChannelProduct_trace_norm_le {P F M : H →L[ℂ] H}
    (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hM : IsHilbertSchmidt (M * P - P * M)) :
    ‖operatorTrace (crossChannelProduct P F M)‖ ≤
      hilbertSchmidtNorm (F * P - P * F) *
        hilbertSchmidtNorm (M * P - P * M) :=
  (norm_operatorTrace_le_traceNorm (crossChannelProduct_isTraceClass hP hF hM)).trans
    (crossChannelProduct_traceNorm_le hP hnP hF hM)

omit [CompleteSpace H] [SeparableSpace H] in
theorem crossChannelProduct_sub_right (P F M M' : H →L[ℂ] H) :
    crossChannelProduct P F M' - crossChannelProduct P F M =
      crossChannelProduct P F (M' - M) := by
  simp only [crossChannelProduct, mul_sub, sub_mul]

theorem crossChannelProduct_trace_difference_norm_le {P F M M' : H →L[ℂ] H}
    (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hM : IsHilbertSchmidt (M * P - P * M))
    (hM' : IsHilbertSchmidt (M' * P - P * M')) :
    ‖operatorTrace (crossChannelProduct P F M') -
      operatorTrace (crossChannelProduct P F M)‖ ≤
      hilbertSchmidtNorm (F * P - P * F) *
        hilbertSchmidtNorm ((M' * P - P * M') - (M * P - P * M)) := by
  let T : TraceOperator H H := ⟨crossChannelProduct P F M,
    crossChannelProduct_isTraceClass hP hF hM⟩
  let T' : TraceOperator H H := ⟨crossChannelProduct P F M',
    crossChannelProduct_isTraceClass hP hF hM'⟩
  have hΔ : IsHilbertSchmidt ((M' - M) * P - P * (M' - M)) := by
    convert hM'.sub hM using 1
    noncomm_ring
  have he : (M' - M) * P - P * (M' - M) =
      (M' * P - P * M') - (M * P - P * M) := by noncomm_ring
  apply (traceOperator_trace_sub_norm_le T T').trans
  change traceNorm (crossChannelProduct P F M' - crossChannelProduct P F M) ≤ _
  rw [crossChannelProduct_sub_right]
  simpa only [he] using crossChannelProduct_traceNorm_le hP hnP hF hΔ

end HighDimensionalNeumannPolya
