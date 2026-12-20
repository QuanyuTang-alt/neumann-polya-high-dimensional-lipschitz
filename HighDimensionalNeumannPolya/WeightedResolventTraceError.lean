module

public import HighDimensionalNeumannPolya.ScaledResolventCompression

/-!
The two linear traces and four Hilbert--Schmidt products control the
actual relative-resolvent trace error. The two nonreal defects are
treated separately.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

set_option maxHeartbeats 800000 in
theorem relativeResolvent_weighted_trace_error
    (T ν P F : H →L[ℂ] H) (α : ℂ) (hT : IsTraceClass T)
    (hTunit : IsUnit (1 - α • T)) (hνunit : IsUnit (1 - α • ν))
    (hP : P * P = P) (hPnorm : ‖P‖ ≤ 1) (hF : IsUnit F)
    (hscalar : IsTraceClass (P * (relativeResolvent (α • ν) - 1) * P))
    (h₁ : IsHilbertSchmidt (F * (T * P - P * ν) * relativeResolvent (α • ν)))
    (h₂ : IsHilbertSchmidt (relativeResolvent (α • ν) * (P * T - ν * P) * F))
    (h₃ : IsHilbertSchmidt (F * T * (1 - P)))
    (h₄ : IsHilbertSchmidt ((1 - P) * T * F))
    (hlin : IsTraceClass
      (relativeResolvent (α • ν) * P * (T * P - P * ν) * relativeResolvent (α • ν) * P))
    (hcomp : IsTraceClass ((1 - P) * T * (1 - P))) :
    let R := relativeResolvent (α • T)
    let G := relativeResolvent (α • ν)
    let Y := T * P - P * ν
    let Yflat := P * T - ν * P
    let Q := 1 - P
    IsTraceClass (R - 1 - P * (G - 1) * P) ∧
      ‖operatorTrace (R - 1 - P * (G - 1) * P)‖ ≤
        ‖α‖ * (‖operatorTrace (G * P * Y * G * P)‖ + ‖operatorTrace (Q * T * Q)‖) +
          ‖α‖ ^ 2 * ‖Ring.inverse F * R * Ring.inverse F‖ *
            (hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * Y * G) +
              hilbertSchmidtNorm (Q * T * F) * hilbertSchmidtNorm (F * T * Q)) := by
  let R := relativeResolvent (α • T)
  let G := relativeResolvent (α • ν)
  let Y := T * P - P * ν
  let Yflat := P * T - ν * P
  let Q := 1 - P
  let L := G * P * Y * G * P
  let C := Q * T * Q
  let U := G * Yflat * R * Y * G * P
  let V := Q * T * R * T * Q
  have hAF : IsHilbertSchmidt ((G * Yflat) * F) := h₂
  have hFB : IsHilbertSchmidt (F * (Y * G * P)) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using h₁.comp_right P
  have hFBnorm : hilbertSchmidtNorm (F * (Y * G * P)) ≤
      hilbertSchmidtNorm (F * Y * G) := by
    calc
      _ ≤ ‖P‖ * hilbertSchmidtNorm (F * Y * G) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using
          hilbertSchmidtNorm_comp_right_le h₁ P
      _ ≤ 1 * hilbertSchmidtNorm (F * Y * G) :=
        mul_le_mul_of_nonneg_right hPnorm (hilbertSchmidtNorm_nonneg _)
      _ = _ := one_mul _
  have hUb := weightedQuadraticProduct_trace_bound (G * Yflat) R (Y * G * P) F hF hAF hFB
  have hUTC : IsTraceClass U := by simpa only [U, mul_assoc] using hUb.1
  have hUnorm : ‖operatorTrace U‖ ≤ ‖Ring.inverse F * R * Ring.inverse F‖ *
      hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * Y * G) := by
    apply (show ‖operatorTrace U‖ ≤ ‖Ring.inverse F * R * Ring.inverse F‖ *
      hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * (Y * G * P)) by
        simpa only [U, mul_assoc] using hUb.2).trans
    exact mul_le_mul_of_nonneg_left hFBnorm
      (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))
  have hVb := weightedQuadraticProduct_trace_bound (Q * T) R (T * Q) F hF h₄
    (by simpa only [mul_assoc] using h₃)
  have hVTC : IsTraceClass V := by simpa only [V, mul_assoc] using hVb.1
  have hVnorm : ‖operatorTrace V‖ ≤ ‖Ring.inverse F * R * Ring.inverse F‖ *
      hilbertSchmidtNorm (Q * T * F) * hilbertSchmidtNorm (F * T * Q) := by
    simpa only [V, mul_assoc] using hVb.2
  have hLTC : IsTraceClass L := hlin
  have hCTC : IsTraceClass C := hcomp
  have hLP := relativeResolvent_scaled_projection_compression T ν P α hTunit hνunit hP
  have hCQ := relativeResolvent_scaled_complement_compression T P α hTunit hP
  change P * R * P - P * G * P = α • L + α ^ 2 • U at hLP
  change Q * R * Q - Q = α • C + α ^ 2 • V at hCQ
  obtain ⟨hDTC, hDtrace⟩ := relativeResolvent_trace_difference_two_compressions
    (hT.smul α) hTunit hP hscalar
  change operatorTrace (R - 1 - P * (G - 1) * P) =
    operatorTrace (P * R * P - P * G * P) + operatorTrace (Q * R * Q - Q) at hDtrace
  rw [hLP, hCQ, operatorTrace_add (hLTC.smul α) (hUTC.smul (α ^ 2)),
    operatorTrace_add (hCTC.smul α) (hVTC.smul (α ^ 2)),
    operatorTrace_smul hLTC, operatorTrace_smul hUTC,
    operatorTrace_smul hCTC, operatorTrace_smul hVTC] at hDtrace
  refine ⟨hDTC, ?_⟩
  rw [hDtrace]
  calc
    _ ≤ (‖α * operatorTrace L‖ + ‖α ^ 2 * operatorTrace U‖) +
        (‖α * operatorTrace C‖ + ‖α ^ 2 * operatorTrace V‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ = (‖α‖ * ‖operatorTrace L‖ + ‖α‖ ^ 2 * ‖operatorTrace U‖) +
        (‖α‖ * ‖operatorTrace C‖ + ‖α‖ ^ 2 * ‖operatorTrace V‖) := by
      simp only [norm_mul, norm_pow]
    _ ≤ (‖α‖ * ‖operatorTrace L‖ + ‖α‖ ^ 2 *
        (‖Ring.inverse F * R * Ring.inverse F‖ *
          hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * Y * G))) +
        (‖α‖ * ‖operatorTrace C‖ + ‖α‖ ^ 2 *
        (‖Ring.inverse F * R * Ring.inverse F‖ *
          hilbertSchmidtNorm (Q * T * F) * hilbertSchmidtNorm (F * T * Q))) :=
      add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hUnorm (sq_nonneg ‖α‖)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVnorm (sq_nonneg ‖α‖)))
    _ = _ := by ring

end HighDimensionalNeumannPolya
