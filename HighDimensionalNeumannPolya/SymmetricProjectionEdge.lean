module

public import HighDimensionalNeumannPolya.WaveLinearTrace
public import HighDimensionalNeumannPolya.DampedPositionTrace
public import HighDimensionalNeumannPolya.MixedProjectionTrace

/-!
Symmetrization of a supported angular edge against a projection.
The cancellation uses cyclic traces of two Hilbert--Schmidt factors,
and so does not require a formal trace of an unlocalized projection.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem projectionEdge_trace_antisymmetric
    (P a A B : H →L[ℂ] H)
    (haA : A * a = a * A) (haB : B * a = a * B)
    (hAP : IsHilbertSchmidt (A * P)) (hBP : IsHilbertSchmidt (B * P)) :
    IsTraceClass (A * (a * P - P * a) * B * P) ∧
      operatorTrace (A * (a * P - P * a) * B * P) =
        -operatorTrace (B * (a * P - P * a) * A * P) := by
  have h₁ := hilbertSchmidt_mul_isTraceClass (hAP.comp_left a) hBP
  have h₂ := hilbertSchmidt_mul_isTraceClass hAP (hBP.comp_left a)
  have h₃ := hilbertSchmidt_mul_isTraceClass (hBP.comp_left a) hAP
  have h₄ := hilbertSchmidt_mul_isTraceClass hBP (hAP.comp_left a)
  simp only [← ContinuousLinearMap.mul_def] at h₁ h₂ h₃ h₄
  have he : A * (a * P - P * a) * B * P =
      (a * (A * P)) * (B * P) - (A * P) * (a * (B * P)) := by
    rw [mul_sub, sub_mul, sub_mul, ← mul_assoc A a, haA]
    noncomm_ring
  have hf : B * (a * P - P * a) * A * P =
      (a * (B * P)) * (A * P) - (B * P) * (a * (A * P)) := by
    rw [mul_sub, sub_mul, sub_mul, ← mul_assoc B a, haB]
    noncomm_ring
  refine ⟨he ▸ h₁.sub h₂, ?_⟩
  have hc₁ := operatorTrace_hilbertSchmidt_mul_cyclic (hAP.comp_left a) hBP
  have hc₂ := operatorTrace_hilbertSchmidt_mul_cyclic hAP (hBP.comp_left a)
  simp only [← ContinuousLinearMap.mul_def] at hc₁ hc₂
  rw [he, hf, operatorTrace_sub h₁ h₂, operatorTrace_sub h₃ h₄, hc₁, hc₂]
  ring

theorem supportedProjectionEdge_trace_symmetrized
    (P a F A B : H →L[ℂ] H)
    (haA : A * a = a * A) (haB : B * a = a * B)
    (hAF : A * F = A) (hFB : F * B = B)
    (hBF : B * F = B) (hFA : F * A = A)
    (hAP : IsHilbertSchmidt (A * P)) (hBP : IsHilbertSchmidt (B * P))
    (hE : IsHilbertSchmidt (F * (a * P - P * a) * F)) :
    IsTraceClass ((F * (a * P - P * a) * F) * (B * P * A - A * P * B)) ∧
      operatorTrace ((F * (a * P - P * a) * F) * (B * P * A - A * P * B)) =
        2 * operatorTrace (A * (a * P - P * a) * B * P) := by
  let E := F * (a * P - P * a) * F
  have hEB := hilbertSchmidt_mul_isTraceClass hE hBP
  have hEA := hilbertSchmidt_mul_isTraceClass hE hAP
  change IsTraceClass (E * (B * P)) at hEB
  change IsTraceClass (E * (A * P)) at hEA
  have h₁ : IsTraceClass (E * (B * P * A)) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hEB.comp_right A
  have h₂ : IsTraceClass (E * (A * P * B)) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hEA.comp_right B
  have ht₁ : operatorTrace (E * (B * P * A)) =
      operatorTrace (A * (a * P - P * a) * B * P) := by
    have ht := operatorTrace_cyclic hEB A
    simp only [← ContinuousLinearMap.mul_def] at ht
    calc
      _ = operatorTrace (A * (E * (B * P))) := by
        simpa only [mul_assoc] using ht.symm
      _ = _ := by
        congr 1
        dsimp only [E]
        simp only [← mul_assoc, hAF]
        simp only [mul_assoc, hFB]
  have ht₂ : operatorTrace (E * (A * P * B)) =
      operatorTrace (B * (a * P - P * a) * A * P) := by
    have ht := operatorTrace_cyclic hEA B
    simp only [← ContinuousLinearMap.mul_def] at ht
    calc
      _ = operatorTrace (B * (E * (A * P))) := by
        simpa only [mul_assoc] using ht.symm
      _ = _ := by
        congr 1
        dsimp only [E]
        simp only [← mul_assoc, hBF]
        simp only [mul_assoc, hFA]
  refine ⟨by rw [mul_sub]; exact h₁.sub h₂, ?_⟩
  change operatorTrace (E * (B * P * A - A * P * B)) = _
  rw [mul_sub, operatorTrace_sub h₁ h₂, ht₁, ht₂]
  have ha := (projectionEdge_trace_antisymmetric P a A B haA haB hAP hBP).2
  rw [← neg_eq_iff_eq_neg.mpr ha]
  ring

omit [SeparableSpace H] in
theorem projection_displacement_path_hilbertSchmidt
    (P A B : H →L[ℂ] H) (hAB : A * B = B * A)
    (hA : IsHilbertSchmidt (A * P - P * A))
    (hB : IsHilbertSchmidt (B * P - P * B)) :
    IsHilbertSchmidt (B * P * A - A * P * B) ∧
      hilbertSchmidtNorm (B * P * A - A * P * B) ≤
        ‖A‖ * hilbertSchmidtNorm (B * P - P * B) +
          ‖B‖ * hilbertSchmidtNorm (A * P - P * A) := by
  have he : B * P * A - A * P * B =
      (B * P - P * B) * A - (A * P - P * A) * B := by
    noncomm_ring
    simp only [hAB]
    abel
  rw [he]
  exact ⟨(hB.comp_right A).sub (hA.comp_right B),
    (hilbertSchmidtNorm_sub_le (hB.comp_right A) (hA.comp_right B)).trans
      (add_le_add (hilbertSchmidtNorm_comp_right_le hB A)
        (hilbertSchmidtNorm_comp_right_le hA B))⟩

theorem supportedProjectionEdge_trace_norm_le
    (P a F A B : H →L[ℂ] H)
    (haA : A * a = a * A) (haB : B * a = a * B)
    (hAF : A * F = A) (hFB : F * B = B)
    (hBF : B * F = B) (hFA : F * A = A) (hAB : A * B = B * A)
    (hAP : IsHilbertSchmidt (A * P)) (hBP : IsHilbertSchmidt (B * P))
    (hA : IsHilbertSchmidt (A * P - P * A))
    (hB : IsHilbertSchmidt (B * P - P * B))
    (hE : IsHilbertSchmidt (F * (a * P - P * a) * F)) :
    IsTraceClass (A * (a * P - P * a) * B * P) ∧
      ‖operatorTrace (A * (a * P - P * a) * B * P)‖ ≤
        hilbertSchmidtNorm (F * (a * P - P * a) * F) *
          (‖A‖ * hilbertSchmidtNorm (B * P - P * B) +
            ‖B‖ * hilbertSchmidtNorm (A * P - P * A)) / 2 := by
  have hs := supportedProjectionEdge_trace_symmetrized P a F A B haA haB
    hAF hFB hBF hFA hAP hBP hE
  have hv := projection_displacement_path_hilbertSchmidt P A B hAB hA hB
  have hn := ((norm_operatorTrace_le_traceNorm hs.1).trans
    (traceNorm_hilbertSchmidt_mul_le hE hv.1)).trans
      (mul_le_mul_of_nonneg_left hv.2 (hilbertSchmidtNorm_nonneg _))
  rw [hs.2, norm_mul] at hn
  norm_num only [Complex.norm_ofNat] at hn
  refine ⟨(projectionEdge_trace_antisymmetric P a A B haA haB hAP hBP).1, ?_⟩
  linarith only [hn]

end HighDimensionalNeumannPolya
