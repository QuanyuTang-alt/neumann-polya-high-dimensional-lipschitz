module

public import HighDimensionalNeumannPolya.MixedProjectionTrace

/-!
An open marked prefix followed by two or more damped factors.
Moving the terminal projection costs the marked commutator explicitly.
No corner identity for the damped operator is assumed.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem openPrefix_mixed_trace_le (P A F D E Y : H →L[ℂ] H)
    (hnP : ‖P‖ ≤ 1) {B η c b k s r : ℝ}
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hc : 0 ≤ c) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hred : IsHilbertSchmidt (A - F * P))
    (hnred : hilbertSchmidtNorm (A - F * P) ≤ η * c * Real.sqrt B)
    (hcomm : IsHilbertSchmidt (F * P - P * F))
    (hncomm : hilbertSchmidtNorm (F * P - P * F) ≤ η * b * Real.sqrt B)
    (hnD : ‖D‖ ≤ k) (hnE : ‖E‖ ≤ 1)
    (hY : IsHilbertSchmidt Y) (hnY : hilbertSchmidtNorm Y ≤ s * Real.sqrt B)
    (hS : IsHilbertSchmidt (F * D * E))
    (hnS : hilbertSchmidtNorm (F * D * E) ≤ Real.sqrt η * r * Real.sqrt B) :
    IsTraceClass (A * D * E * Y) ∧
      ‖operatorTrace (A * D * E * Y)‖ ≤
        (η * ((c + b) * k * s) + Real.sqrt η * (r * s)) * B := by
  let C := (A - F * P) + (F * P - P * F)
  let T := D * E * Y
  have hC : IsHilbertSchmidt C := hred.add hcomm
  have hnC : hilbertSchmidtNorm C ≤ η * (c + b) * Real.sqrt B :=
    ((hilbertSchmidtNorm_add_le hred hcomm).trans (add_le_add hnred hncomm)).trans_eq (by ring)
  have hT : IsHilbertSchmidt T := hY.comp_left (D * E)
  have hnDE : ‖D * E‖ ≤ k :=
    (norm_mul_le _ _).trans ((mul_le_mul hnD hnE (norm_nonneg _) hk).trans_eq (mul_one _))
  have hnT : hilbertSchmidtNorm T ≤ k * s * Real.sqrt B :=
    ((hilbertSchmidtNorm_comp_left_le hY (D * E)).trans
      (mul_le_mul hnDE hnY (hilbertSchmidtNorm_nonneg _) hk)).trans_eq (by ring)
  have herror : IsTraceClass (C * T) := hilbertSchmidt_mul_isTraceClass hC hT
  have hnerror : ‖operatorTrace (C * T)‖ ≤ η * (c + b) * k * s * B := by
    apply (norm_operatorTrace_le_traceNorm herror).trans
    apply (traceNorm_hilbertSchmidt_mul_le hC hT).trans
    apply (mul_le_mul hnC hnT (hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (mul_nonneg hη (add_nonneg hc hb)) (Real.sqrt_nonneg _))).trans_eq
    calc
      _ = η * (c + b) * k * s * Real.sqrt B ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB]
  have hPS : IsHilbertSchmidt (P * (F * D * E)) := hS.comp_left P
  have hnPS : hilbertSchmidtNorm (P * (F * D * E)) ≤ Real.sqrt η * r * Real.sqrt B :=
    (hilbertSchmidtNorm_mul_contraction_left hS hnP).trans hnS
  have hmain : IsTraceClass (P * (F * D * E) * Y) := hilbertSchmidt_mul_isTraceClass hPS hY
  have hnmain : ‖operatorTrace (P * (F * D * E) * Y)‖ ≤ Real.sqrt η * r * s * B := by
    apply (norm_operatorTrace_le_traceNorm hmain).trans
    apply (traceNorm_hilbertSchmidt_mul_le hPS hY).trans
    have hnon : 0 ≤ Real.sqrt η * r * Real.sqrt B :=
      (hilbertSchmidtNorm_nonneg _).trans hnS
    apply (mul_le_mul hnPS hnY (hilbertSchmidtNorm_nonneg _) hnon).trans_eq
    calc
      _ = Real.sqrt η * r * s * Real.sqrt B ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB]
  have he : A * D * E * Y = C * T + P * (F * D * E) * Y := by
    dsimp only [C, T]
    noncomm_ring
  refine ⟨he ▸ herror.add hmain, ?_⟩
  rw [he, operatorTrace_add herror hmain]
  exact ((norm_add_le _ _).trans (add_le_add hnerror hnmain)).trans_eq (by ring)

end HighDimensionalNeumannPolya
