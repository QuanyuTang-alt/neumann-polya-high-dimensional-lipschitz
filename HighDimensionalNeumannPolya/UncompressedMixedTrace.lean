module

public import HighDimensionalNeumannPolya.PrefixMixedTrace

/-!
Restoring the original initial multiplier costs its marked commutator.
The actual mixed word is proved trace class before trace additivity is used.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem uncompressed_projectionPrefix_trace_le (P M S : H →L[ℂ] H)
    (hP : P * P = P) {B η c s K : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (us : List (ProjectionLetter H))
    (hcomm : IsHilbertSchmidt (M * P - P * M))
    (hncomm : hilbertSchmidtNorm (M * P - P * M) ≤ η * c * Real.sqrt B)
    (hS : IsHilbertSchmidt S) (hnS : hilbertSchmidtNorm S ≤ s * Real.sqrt B)
    (hnword : ‖projectionWord P us‖ ≤ projectionProductBudget us)
    (hcompressed : IsTraceClass ((P * M * projectionWord P us) * S))
    (hncompressed : ‖operatorTrace ((P * M * projectionWord P us) * S)‖ ≤ η * K * B) :
    IsTraceClass ((M * projectionWord P us) * S) ∧
      ‖operatorTrace ((M * projectionWord P us) * S)‖ ≤
        η * (K + c * projectionProductBudget us * s) * B := by
  let C := M * P - P * M
  let Y := projectionWord P us * S
  have hY := hS.comp_left (projectionWord P us)
  have hnY : hilbertSchmidtNorm Y ≤ projectionProductBudget us * s * Real.sqrt B := by
    apply (hilbertSchmidtNorm_comp_left_le hS (projectionWord P us)).trans
    exact (mul_le_mul hnword hnS (hilbertSchmidtNorm_nonneg _)
      (projectionProductBudget_nonneg us)).trans_eq (by ring)
  have herror : IsTraceClass (C * Y) := hilbertSchmidt_mul_isTraceClass hcomm hY
  have hnerror : ‖operatorTrace (C * Y)‖ ≤
      η * c * projectionProductBudget us * s * B := by
    apply (norm_operatorTrace_le_traceNorm herror).trans
    apply (traceNorm_hilbertSchmidt_mul_le hcomm hY).trans
    apply (mul_le_mul hncomm hnY (hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (mul_nonneg hη hc) (Real.sqrt_nonneg _))).trans_eq
    calc
      _ = η * c * projectionProductBudget us * s * Real.sqrt B ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB]
  have he : (M * projectionWord P us) * S =
      (P * M * projectionWord P us) * S + C * Y := by
    dsimp only [C, Y]
    have hPY : P * (projectionWord P us * S) = projectionWord P us * S := by
      rw [← mul_assoc, projectionWord_left P hP us]
    rw [sub_mul, mul_assoc M P, hPY]
    noncomm_ring
  refine ⟨he ▸ hcompressed.add herror, ?_⟩
  rw [he, operatorTrace_add hcompressed herror]
  exact ((norm_add_le _ _).trans (add_le_add hncompressed hnerror)).trans_eq (by ring)

end HighDimensionalNeumannPolya
