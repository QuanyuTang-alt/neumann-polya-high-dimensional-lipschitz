module

public import HighDimensionalNeumannPolya.WeightedResolventCorrection

/-!
Cyclic weighted trace products for both spatial-cutoff segments.
The first segment uses two Hilbert--Schmidt factors and two weighted
resolvents; the second uses a single nuclear weighted perturbation.
The linear term retains the exact zero-trace cancellation.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem operatorTrace_unit_conjugate (A F : H →L[ℂ] H)
    (hA : IsTraceClass A) (hF : IsUnit F) :
    operatorTrace (F * A * Ring.inverse F) = operatorTrace A := by
  have h := operatorTrace_cyclic (hA.comp_right (Ring.inverse F)) F
  change operatorTrace (F * (A * Ring.inverse F)) =
    operatorTrace (A * Ring.inverse F * F) at h
  simpa only [mul_assoc, Ring.inverse_mul_cancel F hF, mul_one] using h

omit [CompleteSpace H] [SeparableSpace H] in
theorem weightedPerturbationProduct_eq (D U F : H →L[ℂ] H) (hF : IsUnit F) :
    D * U = F *
      ((Ring.inverse F * D * Ring.inverse F) * (F * U * F)) * Ring.inverse F := by
  symm
  calc
    _ = (F * Ring.inverse F) * D * (Ring.inverse F * F) * U *
        (F * Ring.inverse F) := by noncomm_ring
    _ = _ := by rw [Ring.mul_inverse_cancel F hF, Ring.inverse_mul_cancel F hF]; simp

theorem weightedPerturbationProduct_trace_bound (D U F : H →L[ℂ] H) (hF : IsUnit F)
    (hD : IsHilbertSchmidt (Ring.inverse F * D * Ring.inverse F))
    (hU : IsHilbertSchmidt (F * U * F)) :
    IsTraceClass (D * U) ∧ ‖operatorTrace (D * U)‖ ≤
      hilbertSchmidtNorm (Ring.inverse F * D * Ring.inverse F) *
        hilbertSchmidtNorm (F * U * F) := by
  have hC := hilbertSchmidt_mul_isTraceClass hD hU
  rw [weightedPerturbationProduct_eq D U F hF]
  refine ⟨(hC.comp_left F).comp_right _, ?_⟩
  rw [operatorTrace_unit_conjugate _ F hC hF]
  exact (norm_operatorTrace_le_traceNorm hC).trans
    (traceNorm_hilbertSchmidt_mul_le hD hU)

theorem weightedResolvent_linear_trace_bound (R G P U F : H →L[ℂ] H)
    (hF : IsUnit F) (hU : IsTraceClass U) (hUzero : operatorTrace U = 0)
    (hlin : IsTraceClass (P * (G - 1) * U))
    (hD : IsHilbertSchmidt (Ring.inverse F * (R - 1 - P * (G - 1)) * Ring.inverse F))
    (hA : IsHilbertSchmidt (F * U * F)) :
    ‖operatorTrace (R * U)‖ ≤ ‖operatorTrace (P * (G - 1) * U)‖ +
      hilbertSchmidtNorm (Ring.inverse F * (R - 1 - P * (G - 1)) * Ring.inverse F) *
        hilbertSchmidtNorm (F * U * F) := by
  let D := R - 1 - P * (G - 1)
  obtain ⟨hDU, hb⟩ := weightedPerturbationProduct_trace_bound D U F hF hD hA
  have he : R * U = U + P * (G - 1) * U + D * U := by
    dsimp only [D]
    noncomm_ring
  rw [he, operatorTrace_add (hU.add hlin) hDU, operatorTrace_add hU hlin,
    hUzero, zero_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hb)

theorem weightedResolvent_double_trace_bound (R₁ R₀ U F : H →L[ℂ] H)
    (hF : IsUnit F) (hU : IsHilbertSchmidt (F * U * F)) :
    IsTraceClass (R₁ * U * R₀ * U) ∧ ‖operatorTrace (R₁ * U * R₀ * U)‖ ≤
      ‖Ring.inverse F * R₁ * Ring.inverse F‖ *
        ‖Ring.inverse F * R₀ * Ring.inverse F‖ * hilbertSchmidtNorm (F * U * F) ^ 2 := by
  let A := F * U * F
  let S₁ := Ring.inverse F * R₁ * Ring.inverse F
  let S₀ := Ring.inverse F * R₀ * Ring.inverse F
  have hSA : IsHilbertSchmidt (S₁ * A * S₀) := (hU.comp_left S₁).comp_right S₀
  have hC : IsTraceClass (S₁ * A * S₀ * A) := hilbertSchmidt_mul_isTraceClass hSA hU
  have he : R₁ * U * R₀ * U = F * (S₁ * A * S₀ * A) * Ring.inverse F := by
    dsimp only [S₁, S₀, A]
    symm
    calc
      _ = (F * Ring.inverse F) * R₁ * (Ring.inverse F * F) * U *
          (F * Ring.inverse F) * R₀ * (Ring.inverse F * F) * U *
            (F * Ring.inverse F) := by noncomm_ring
      _ = _ := by rw [Ring.mul_inverse_cancel F hF, Ring.inverse_mul_cancel F hF]; simp
  rw [he]
  refine ⟨(hC.comp_left F).comp_right _, ?_⟩
  rw [operatorTrace_unit_conjugate _ F hC hF]
  calc
    _ ≤ traceNorm (S₁ * A * S₀ * A) := norm_operatorTrace_le_traceNorm hC
    _ ≤ hilbertSchmidtNorm (S₁ * A * S₀) * hilbertSchmidtNorm A :=
      traceNorm_hilbertSchmidt_mul_le hSA hU
    _ ≤ (‖S₀‖ * hilbertSchmidtNorm (S₁ * A)) * hilbertSchmidtNorm A :=
      mul_le_mul_of_nonneg_right (hilbertSchmidtNorm_comp_right_le (hU.comp_left S₁) S₀)
        (hilbertSchmidtNorm_nonneg _)
    _ ≤ (‖S₀‖ * (‖S₁‖ * hilbertSchmidtNorm A)) * hilbertSchmidtNorm A := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hU S₁)
          (norm_nonneg S₀)) (hilbertSchmidtNorm_nonneg A)
    _ = _ := by ring

theorem weightedResolvent_interpolation_trace_difference
    (T U F : H →L[ℂ] H) (α β : ℂ)
    (hθ : IsUnit (1 - α • (T + β • U))) (hT : IsUnit (1 - α • T))
    (hF : IsUnit F) (hA : IsHilbertSchmidt (F * U * F)) :
    let Rθ := relativeResolvent (α • (T + β • U))
    let R := relativeResolvent (α • T)
    IsTraceClass ((Rθ - R) * U) ∧
      operatorTrace ((Rθ - R) * U) = (α * β) * operatorTrace (Rθ * U * R * U) ∧
      ‖operatorTrace ((Rθ - R) * U)‖ ≤ ‖α‖ * ‖β‖ *
        ‖Ring.inverse F * Rθ * Ring.inverse F‖ *
          ‖Ring.inverse F * R * Ring.inverse F‖ * hilbertSchmidtNorm (F * U * F) ^ 2 := by
  let Rθ := relativeResolvent (α • (T + β • U))
  let R := relativeResolvent (α • T)
  obtain ⟨hC, hb⟩ := weightedResolvent_double_trace_bound Rθ R U F hF hA
  dsimp only
  rw [relativeResolvent_interpolation_sub_eq T U α β hθ hT, smul_mul_assoc]
  refine ⟨hC.smul _, operatorTrace_smul hC _, ?_⟩
  rw [operatorTrace_smul hC, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg α) (norm_nonneg β))).trans_eq
    (by ring)

theorem weightedResolvent_first_segment_trace_bound
    (T G P U F : H →L[ℂ] H) (α β : ℂ)
    (hθ : IsUnit (1 - α • (T + β • U))) (hT : IsUnit (1 - α • T))
    (hF : IsUnit F) (hU : IsTraceClass U) (hUzero : operatorTrace U = 0)
    (hlin : IsTraceClass (P * (G - 1) * U))
    (hD : IsHilbertSchmidt (Ring.inverse F *
      (relativeResolvent (α • T) - 1 - P * (G - 1)) * Ring.inverse F))
    (hA : IsHilbertSchmidt (F * U * F)) :
    let Rθ := relativeResolvent (α • (T + β • U))
    let R := relativeResolvent (α • T)
    ‖operatorTrace (Rθ * U)‖ ≤
      ‖operatorTrace (P * (G - 1) * U)‖ +
        hilbertSchmidtNorm (Ring.inverse F * (R - 1 - P * (G - 1)) * Ring.inverse F) *
          hilbertSchmidtNorm (F * U * F) +
        ‖α‖ * ‖β‖ * ‖Ring.inverse F * Rθ * Ring.inverse F‖ *
          ‖Ring.inverse F * R * Ring.inverse F‖ * hilbertSchmidtNorm (F * U * F) ^ 2 := by
  let Rθ := relativeResolvent (α • (T + β • U))
  let R := relativeResolvent (α • T)
  have hbase := weightedResolvent_linear_trace_bound R G P U F hF hU hUzero hlin hD hA
  obtain ⟨hδ, _, hδbound⟩ := weightedResolvent_interpolation_trace_difference T U F α β
    hθ hT hF hA
  change IsTraceClass ((Rθ - R) * U) at hδ
  have hRU : IsTraceClass (R * U) := hU.comp_left R
  have he : Rθ * U = R * U + (Rθ - R) * U := by noncomm_ring
  dsimp only
  rw [he, operatorTrace_add hRU hδ]
  exact (norm_add_le _ _).trans (add_le_add hbase hδbound)

omit [SeparableSpace H] in
theorem weightedResolvent_nuclear_trace_bound (R Y F : H →L[ℂ] H)
    (hF : IsUnit F) (hY : IsTraceClass (F * Y * F)) :
    IsTraceClass (R * Y) ∧ ‖operatorTrace (R * Y)‖ ≤
      ‖Ring.inverse F * R * Ring.inverse F‖ * traceNorm (F * Y * F) := by
  let C := (Ring.inverse F * R * Ring.inverse F) * (F * Y * F)
  have hC : IsTraceClass C := hY.comp_left _
  rw [weightedPerturbationProduct_eq R Y F hF]
  refine ⟨(hC.comp_left F).comp_right _, ?_⟩
  rw [operatorTrace_unit_conjugate _ F hC hF]
  exact (norm_operatorTrace_le_traceNorm hC).trans (traceNorm_comp_left_le hY _)

end HighDimensionalNeumannPolya
