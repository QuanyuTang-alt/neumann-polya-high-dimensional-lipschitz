module

public import HighDimensionalNeumannPolya.ResolventCompressionAlgebra
public import HighDimensionalNeumannPolya.HilbertSchmidtNorm
public import HighDimensionalNeumannPolya.TraceContinuity
public import HighDimensionalNeumannPolya.TestTraceExpansion

/-!
Trace-class resolvent differences, their exact two-compression trace
identity, and a weighted quadratic trace estimate. All inverses are
actual two-sided ring inverses. No angular kernel estimate is assumed here.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem relativeResolvent_sub_one_isTraceClass {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hunit : IsUnit (1 - T)) :
    IsTraceClass (relativeResolvent T - 1) := by
  rw [← relativeResolvent_mul T hunit]
  exact hT.comp_left (relativeResolvent T)

theorem traceNorm_relativeResolvent_sub_one_le {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hunit : IsUnit (1 - T)) :
    traceNorm (relativeResolvent T - 1) ≤ ‖relativeResolvent T‖ * traceNorm T := by
  rw [← relativeResolvent_mul T hunit]
  exact traceNorm_comp_left_le hT (relativeResolvent T)

theorem operatorTrace_projection_corner {A P : H →L[ℂ] H}
    (hA : IsTraceClass A) (hP : P * P = P) :
    operatorTrace (P * A * P) = operatorTrace (A * P) := by
  have h := operatorTrace_cyclic (hA.comp_right P) P
  change operatorTrace (P * (A * P)) = operatorTrace (A * P * P) at h
  rw [mul_assoc, hP] at h
  simpa only [mul_assoc] using h

theorem operatorTrace_two_compressions {A P : H →L[ℂ] H}
    (hA : IsTraceClass A) (hP : P * P = P) :
    operatorTrace A = operatorTrace (P * A * P) +
      operatorTrace ((1 - P) * A * (1 - P)) := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by noncomm_ring [hP]
  have hsum := operatorTrace_add (hA.comp_right P) (hA.comp_right (1 - P))
  change operatorTrace (A * P + A * (1 - P)) =
    operatorTrace (A * P) + operatorTrace (A * (1 - P)) at hsum
  rw [operatorTrace_projection_corner hA hP, operatorTrace_projection_corner hA hQ,
    ← hsum, ← mul_add]
  simp only [add_sub_cancel, mul_one]

theorem relativeResolvent_trace_difference_two_compressions
    {T b P : H →L[ℂ] H} (hT : IsTraceClass T)
    (hunit : IsUnit (1 - T)) (hP : P * P = P)
    (hb : IsTraceClass (P * (relativeResolvent b - 1) * P)) :
    IsTraceClass (relativeResolvent T - 1 - P * (relativeResolvent b - 1) * P) ∧
      operatorTrace (relativeResolvent T - 1 - P * (relativeResolvent b - 1) * P) =
        operatorTrace (P * relativeResolvent T * P - P * relativeResolvent b * P) +
          operatorTrace ((1 - P) * relativeResolvent T * (1 - P) - (1 - P)) := by
  let D := relativeResolvent T - 1 - P * (relativeResolvent b - 1) * P
  have hD : IsTraceClass D := (relativeResolvent_sub_one_isTraceClass hT hunit).sub hb
  have hDP : P * D * P = P * relativeResolvent T * P - P * relativeResolvent b * P := by
    dsimp only [D]
    noncomm_ring [hP]
    simp only [← mul_assoc, hP]
  have hDQ : (1 - P) * D * (1 - P) =
      (1 - P) * relativeResolvent T * (1 - P) - (1 - P) := by
    dsimp only [D]
    noncomm_ring [hP]
  refine ⟨hD, ?_⟩
  change operatorTrace D = _
  rw [operatorTrace_two_compressions hD hP, hDP, hDQ]

omit [CompleteSpace H] in
theorem weightedQuadraticProduct_eq (A R B F : H →L[ℂ] H) (hF : IsUnit F) :
    A * R * B = (A * F) * (Ring.inverse F * R * Ring.inverse F) * (F * B) := by
  calc
    _ = A * ((F * Ring.inverse F) * R * (Ring.inverse F * F)) * B := by
      rw [Ring.mul_inverse_cancel F hF, Ring.inverse_mul_cancel F hF, one_mul, mul_one]
    _ = _ := by noncomm_ring

variable [SeparableSpace H]

theorem weightedQuadraticProduct_trace_bound (A R B F : H →L[ℂ] H)
    (hF : IsUnit F) (hAF : IsHilbertSchmidt (A * F))
    (hFB : IsHilbertSchmidt (F * B)) :
    IsTraceClass (A * R * B) ∧
      ‖operatorTrace (A * R * B)‖ ≤
        ‖Ring.inverse F * R * Ring.inverse F‖ *
          hilbertSchmidtNorm (A * F) * hilbertSchmidtNorm (F * B) := by
  rw [weightedQuadraticProduct_eq A R B F hF]
  let S := Ring.inverse F * R * Ring.inverse F
  have hclass := hilbertSchmidt_mul_isTraceClass (hAF.comp_right S) hFB
  refine ⟨hclass, (norm_operatorTrace_le_traceNorm hclass).trans ?_⟩
  exact (traceNorm_hilbertSchmidt_mul_le (hAF.comp_right S) hFB).trans
    (mul_le_mul_of_nonneg_right (hilbertSchmidtNorm_comp_right_le hAF S)
      (hilbertSchmidtNorm_nonneg _))

end HighDimensionalNeumannPolya
