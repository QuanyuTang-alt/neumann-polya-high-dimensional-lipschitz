module

public import HighDimensionalNeumannPolya.ThreeWeightComparison
public import HighDimensionalNeumannPolya.SmoothRelativeCornerTrace

/-!
The cyclic linear trace of the three-weight numerator. Pure projection
terms are finite word defects; the remaining single-position term
uses its literal kernel trace and one two-factor correction.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem projectionSandwich_singlePosition_trace_le
    {P F L : H →L[ℂ] H} (hPP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B c s K : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hnF : hilbertSchmidtNorm (F * P - P * F) ≤ c * Real.sqrt B)
    (hL : IsHilbertSchmidt L) (hnL : hilbertSchmidtNorm L ≤ s * Real.sqrt B)
    (hsingle : IsTraceClass (P * F * L)) (htrace : ‖operatorTrace (P * F * L)‖ ≤ K * B) :
    IsTraceClass (P * F * P * L * P) ∧
      ‖operatorTrace (P * F * P * L * P)‖ ≤ (K + c * s) * B := by
  have hleak := (hF.comp_left P).neg
  have hleakN : hilbertSchmidtNorm (P * F * (1 - P)) ≤
      hilbertSchmidtNorm (F * P - P * F) := by
    rw [projection_left_leak P F hPP, hilbertSchmidtNorm_neg]
    exact hilbertSchmidtNorm_mul_contraction_left hF hnP
  have hleakHS : IsHilbertSchmidt (P * F * (1 - P)) := by
    rw [projection_left_leak P F hPP]
    exact hleak
  have hLP : IsHilbertSchmidt (L * P) := hL.comp_right P
  have hpair := hilbertSchmidt_mul_isTraceClass hleakHS hLP
  have hpairN : ‖operatorTrace (P * F * (1 - P) * (L * P))‖ ≤ c * s * B := by
    apply (norm_operatorTrace_le_traceNorm hpair).trans
    apply (traceNorm_hilbertSchmidt_mul_le hleakHS hLP).trans
    have hn := mul_le_mul (hleakN.trans hnF)
      ((hilbertSchmidtNorm_mul_contraction_right hL hnP).trans hnL)
        (hilbertSchmidtNorm_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))
    exact hn.trans_eq (by
      calc
        _ = c * s * Real.sqrt B ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hB])
  have hPT : P * (P * F * L) = P * F * L := by
    simp only [← mul_assoc, hPP]
  have hsingleP : IsTraceClass (P * F * L * P) := hsingle.comp_right P
  have he : P * F * P * L * P =
      P * F * L * P - P * F * (1 - P) * (L * P) := by noncomm_ring
  refine ⟨he ▸ hsingleP.sub hpair, ?_⟩
  rw [he, operatorTrace_sub_traceClass hsingleP hpair,
    operatorTrace_supported_right hsingle hPT]
  exact ((norm_sub_le _ _).trans (add_le_add htrace hpairN)).trans_eq (by ring)

def threeWeightCyclicTraceBudget (f u v k : ProjectionLetter H) : ℝ :=
  projectionTraceBudget [f, v, u] + projectionTraceBudget [f, u, v] +
    projectionTraceBudget [f, u, k, u]

omit [CompleteSpace H] [SeparableSpace H] in
theorem threeWeightCyclicTraceBudget_nonneg (f u v k : ProjectionLetter H) :
    0 ≤ threeWeightCyclicTraceBudget f u v k :=
  add_nonneg (add_nonneg (projectionTraceBudget_nonneg _) (projectionTraceBudget_nonneg _))
    (projectionTraceBudget_nonneg _)

omit [CompleteSpace H] [SeparableSpace H] in
theorem threeWeight_cyclic_linear_eq (P : H →L[ℂ] H)
    (f u v k : ProjectionLetter H) (L : H →L[ℂ] H) :
    P * f.operator * P * threeWeightNumerator P u.operator v.operator k.operator L * P -
      P * f.operator * threeWeightReference u.operator v.operator k.operator * P =
        projectionWordDefect P [f, v, u] + projectionWordDefect P [f, u, v] -
          projectionWordDefect P [f, u, k, u] + P * f.operator * P * L * P := by
  simp only [threeWeightNumerator, threeWeightReference, projectionWordDefect,
    projectionWord, projectionFreeProduct, mul_one, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc]
  abel

theorem threeWeight_cyclic_linear_trace_le (P : H →L[ℂ] H)
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) {B s K : ℝ} (hB : 0 ≤ B)
    (f u v k : ProjectionLetter H)
    (hf : ProjectionLetterControlled P B f) (hu : ProjectionLetterControlled P B u)
    (hv : ProjectionLetterControlled P B v) (hk : ProjectionLetterControlled P B k)
    {L : H →L[ℂ] H} (hL : IsHilbertSchmidt L)
    (hnL : hilbertSchmidtNorm L ≤ s * Real.sqrt B)
    (hsingle : IsTraceClass (P * f.operator * L))
    (htrace : ‖operatorTrace (P * f.operator * L)‖ ≤ K * B) :
    IsTraceClass (P * f.operator * P * threeWeightNumerator P u.operator v.operator k.operator L * P -
      P * f.operator * threeWeightReference u.operator v.operator k.operator * P) ∧
      ‖operatorTrace (P * f.operator * P *
        threeWeightNumerator P u.operator v.operator k.operator L * P -
          P * f.operator * threeWeightReference u.operator v.operator k.operator * P)‖ ≤
            (threeWeightCyclicTraceBudget f u v k + K + (f.commutatorBound : ℝ) * s) * B := by
  have hc : ∀ z ∈ [f, u, v, k], ProjectionLetterControlled P B z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hf
    · exact hu
    · exact hv
    · exact hk
  have h₁ := projectionWord_estimates P hPP hnP hB [f, v, u]
    (fun z hz => hc z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto))
  have h₂ := projectionWord_estimates P hPP hnP hB [f, u, v]
    (fun z hz => hc z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto))
  have h₃ := projectionWord_estimates P hPP hnP hB [f, u, k, u]
    (fun z hz => hc z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto))
  have h₄ := projectionSandwich_singlePosition_trace_le hPP hnP hB f.commutatorBound.coe_nonneg
    hf.2.1 hf.2.2 hL hnL hsingle htrace
  have hD₁ := h₁.2.2.2.2.1
  have hD₂ := h₂.2.2.2.2.1
  have hD₃ := h₃.2.2.2.2.1
  rw [threeWeight_cyclic_linear_eq P f u v k L]
  refine ⟨((hD₁.add hD₂).sub hD₃).add h₄.1, ?_⟩
  rw [operatorTrace_add ((hD₁.add hD₂).sub hD₃) h₄.1,
    operatorTrace_sub_traceClass (hD₁.add hD₂) hD₃, operatorTrace_add hD₁ hD₂]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans
  have hbound := add_le_add (add_le_add (add_le_add
    ((norm_operatorTrace_le_traceNorm hD₁).trans h₁.2.2.2.2.2)
    ((norm_operatorTrace_le_traceNorm hD₂).trans h₂.2.2.2.2.2))
    ((norm_operatorTrace_le_traceNorm hD₃).trans h₃.2.2.2.2.2)) h₄.2
  exact hbound.trans_eq (by dsimp only [threeWeightCyclicTraceBudget]; ring)

end HighDimensionalNeumannPolya
