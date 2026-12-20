module

public import HighDimensionalNeumannPolya.ConvexDerivativeLeakTrace

/-!
Passing from the derivative corner to the actual full trace. The
two correction terms are genuine products of Hilbert--Schmidt operators.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def derivativeCyclicCorner (P F V M : H →L[ℂ] H) : H →L[ℂ] H :=
  P * F * P * V * P - P * F * M * P

theorem projectionDerivative_off_trace {P F E : H →L[ℂ] H}
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) {B c e : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hnF : hilbertSchmidtNorm (F * P - P * F) ≤ c * Real.sqrt B)
    (hE : IsHilbertSchmidt E) (hnE : hilbertSchmidtNorm E ≤ e * Real.sqrt B) :
    IsTraceClass ((1 - P) * F * P * E) ∧
      ‖operatorTrace ((1 - P) * F * P * E)‖ ≤ c * e * B := by
  have he : (1 - P) * F * P = (F * P - P * F) * P := by
    simp only [sub_mul, one_mul, mul_assoc, hPP]
  have hL : IsHilbertSchmidt ((1 - P) * F * P) := he ▸ hF.comp_right P
  have hnL : hilbertSchmidtNorm ((1 - P) * F * P) ≤ c * Real.sqrt B := by
    rw [he]
    exact (hilbertSchmidtNorm_mul_contraction_right hF hnP).trans hnF
  have hT := hilbertSchmidt_mul_isTraceClass hL hE
  refine ⟨hT, ?_⟩
  exact ((norm_operatorTrace_le_traceNorm hT).trans
    (traceNorm_hilbertSchmidt_mul_le hL hE)).trans
      ((mul_le_mul hnL hnE (hilbertSchmidtNorm_nonneg _)
        (mul_nonneg hc (Real.sqrt_nonneg _))).trans_eq (by
          calc
            _ = c * e * Real.sqrt B ^ 2 := by ring
            _ = _ := by rw [Real.sq_sqrt hB]))

theorem projectionDerivative_full_trace {P F V M : H →L[ℂ] H}
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) {B c e m K : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hFP : IsHilbertSchmidt (F * P))
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hnF : hilbertSchmidtNorm (F * P - P * F) ≤ c * Real.sqrt B)
    (hE : IsHilbertSchmidt (V - M * P))
    (hnE : hilbertSchmidtNorm (V - M * P) ≤ e * Real.sqrt B)
    (hM : IsHilbertSchmidt (M * P - P * M))
    (hnM : hilbertSchmidtNorm (M * P - P * M) ≤ m * Real.sqrt B)
    (hcorner : IsTraceClass (derivativeCyclicCorner P F V M))
    (hncorner : ‖operatorTrace (derivativeCyclicCorner P F V M)‖ ≤ K * B) :
    IsTraceClass (F * P * (V - M * P)) ∧
      ‖operatorTrace (F * P * (V - M * P))‖ ≤ (K + c * m + c * e) * B := by
  let T := F * P * (V - M * P)
  let C := derivativeCyclicCorner P F V M
  let X := crossChannelProduct P F M
  let O := (1 - P) * F * P * (V - M * P)
  have hT : IsTraceClass T := hilbertSchmidt_mul_isTraceClass hFP hE
  have hPT : IsTraceClass (P * T) := hT.comp_left P
  have hX : IsTraceClass X := crossChannelProduct_isTraceClass hPP hF hM
  have hnX : ‖operatorTrace X‖ ≤ c * m * B :=
    (crossChannelProduct_trace_norm_le hPP hnP hF hM).trans
      ((mul_le_mul hnF hnM (hilbertSchmidtNorm_nonneg _)
        (mul_nonneg hc (Real.sqrt_nonneg _))).trans_eq (by
          calc
            _ = c * m * Real.sqrt B ^ 2 := by ring
            _ = _ := by rw [Real.sq_sqrt hB]))
  have hO := projectionDerivative_off_trace hPP hnP hB hc hF hnF hE hnE
  have he : P * T * P = C + X := by
    dsimp only [T, C, derivativeCyclicCorner, X, crossChannelProduct]
    simp only [mul_sub, sub_mul, mul_assoc, hPP, mul_one]
    noncomm_ring
  have heT : T = P * T + O := by
    dsimp only [O, T]
    noncomm_ring
  have hsupport : P * (P * T) = P * T := by rw [← mul_assoc, hPP]
  have ht : operatorTrace T = operatorTrace C + operatorTrace X + operatorTrace O := by
    rw [heT, operatorTrace_add hPT hO.1, ← operatorTrace_supported_right hPT hsupport,
      he, operatorTrace_add hcorner hX]
  refine ⟨hT, ?_⟩
  change ‖operatorTrace T‖ ≤ _
  rw [ht]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hncorner hnX) hO.2).trans_eq (by ring))

end HighDimensionalNeumannPolya
