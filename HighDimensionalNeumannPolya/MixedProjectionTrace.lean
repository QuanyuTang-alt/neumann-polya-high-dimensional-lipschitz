module

public import HighDimensionalNeumannPolya.ProjectionWords

/-!
Paired trace bounds for words with two weighted position factors.
For a single factor and a remaining projection path, reduce that path
and retain the actual single-factor projection trace.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem twoPositionFactors_traceNorm_le {S T : H →L[ℂ] H}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) (Y Z : H →L[ℂ] H) :
    IsTraceClass (S * Y * T * Z) ∧
      traceNorm (S * Y * T * Z) ≤
        ‖Y‖ * ‖Z‖ * hilbertSchmidtNorm S * hilbertSchmidtNorm T := by
  have hSY := hS.comp_right Y
  have hTZ := hT.comp_right Z
  have hclass := hilbertSchmidt_mul_isTraceClass hSY hTZ
  refine ⟨by simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hclass, ?_⟩
  rw [mul_assoc (S * Y)]
  apply (traceNorm_hilbertSchmidt_mul_le hSY hTZ).trans
  have h := mul_le_mul (hilbertSchmidtNorm_comp_right_le hS Y)
    (hilbertSchmidtNorm_comp_right_le hT Z) (hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))
  exact h.trans_eq (by ring)

theorem twoPositionFactors_relativeTrace_le {S T : H →L[ℂ] H}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) (Y Z : H →L[ℂ] H)
    {B s t : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (_ht : 0 ≤ t)
    (hnS : hilbertSchmidtNorm S ≤ s * Real.sqrt B)
    (hnT : hilbertSchmidtNorm T ≤ t * Real.sqrt B) :
    IsTraceClass (S * Y * T * Z) ∧
      ‖operatorTrace (S * Y * T * Z)‖ ≤ ‖Y‖ * ‖Z‖ * s * t * B := by
  have h := twoPositionFactors_traceNorm_le hS hT Y Z
  refine ⟨h.1, (norm_operatorTrace_le_traceNorm h.1).trans (h.2.trans ?_)⟩
  calc
    _ = (‖Y‖ * ‖Z‖) * (hilbertSchmidtNorm S * hilbertSchmidtNorm T) := by ring
    _ ≤ (‖Y‖ * ‖Z‖) * ((s * Real.sqrt B) * (t * Real.sqrt B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hnS hnT (hilbertSchmidtNorm_nonneg _) (mul_nonneg hs (Real.sqrt_nonneg _)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      calc
        _ = ‖Y‖ * ‖Z‖ * s * t * Real.sqrt B ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hB]

theorem onePositionFactor_projectionWord_trace_le
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B s K : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s)
    (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u)
    {S : H →L[ℂ] H} (hS : IsHilbertSchmidt S)
    (hnS : hilbertSchmidtNorm S ≤ s * Real.sqrt B)
    (hsingle : IsTraceClass (S * (P * projectionFreeProduct us)))
    (htrace : ‖operatorTrace (S * (P * projectionFreeProduct us))‖ ≤ K * B) :
    IsTraceClass (S * projectionWord P us) ∧
      ‖operatorTrace (S * projectionWord P us)‖ ≤
        (2 * s * projectionCommutatorBudget us + K) * B := by
  obtain ⟨hcomm, hcn, hdef, hdn, _, _⟩ := projectionWord_estimates P hP hnP hB us hc
  have he : projectionWord P us - P * projectionFreeProduct us =
      projectionWordDefect P us +
        P * (projectionFreeProduct us * P - P * projectionFreeProduct us) := by
    have hPP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
    dsimp only [projectionWordDefect]
    noncomm_ring
    simp only [hPP]
  have hrem : IsHilbertSchmidt (projectionWord P us - P * projectionFreeProduct us) :=
    he ▸ hdef.add (hcomm.comp_left P)
  have hnrem : hilbertSchmidtNorm (projectionWord P us - P * projectionFreeProduct us) ≤
      2 * projectionCommutatorBudget us * Real.sqrt B := by
    rw [he]
    have h := (hilbertSchmidtNorm_add_le hdef (hcomm.comp_left P)).trans
      (add_le_add hdn ((hilbertSchmidtNorm_mul_contraction_left hcomm hnP).trans hcn))
    simpa only [← ContinuousLinearMap.mul_def, two_mul, add_mul] using h
  have hpair := hilbertSchmidt_mul_isTraceClass hS hrem
  have hsplit : S * projectionWord P us =
      S * (projectionWord P us - P * projectionFreeProduct us) +
        S * (P * projectionFreeProduct us) := by noncomm_ring
  refine ⟨hsplit ▸ hpair.add hsingle, ?_⟩
  rw [hsplit, operatorTrace_add hpair hsingle]
  apply (norm_add_le _ _).trans
  apply (add_le_add
    ((norm_operatorTrace_le_traceNorm hpair).trans (traceNorm_hilbertSchmidt_mul_le hS hrem))
      htrace).trans
  have h := mul_le_mul hnS hnrem (hilbertSchmidtNorm_nonneg _)
    (mul_nonneg hs (Real.sqrt_nonneg _))
  apply (add_le_add h (le_refl (K * B))).trans_eq
  calc
    _ = 2 * s * projectionCommutatorBudget us * Real.sqrt B ^ 2 + K * B := by ring
    _ = _ := by rw [Real.sq_sqrt hB]; ring

end HighDimensionalNeumannPolya
