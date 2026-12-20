module

public import HighDimensionalNeumannPolya.DampedAngularKernelTrace

/-!
The algebraic part of mixed-edge symmetrization. The insertion and the
complementary position edge are different operators; the required
antisymmetry will be supplied by the genuine q_tau two-kernel identity.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem supportedMixedEdge_trace_symmetrized
    (P S a F A B : H →L[ℂ] H)
    (hAF : A * F = A) (hFB : F * B = B)
    (hBF : B * F = B) (hFA : F * A = A)
    (hAP : IsHilbertSchmidt (A * P)) (hBP : IsHilbertSchmidt (B * P))
    (hE : IsHilbertSchmidt (F * (a * S - S * a) * F))
    (hswap : operatorTrace (A * (a * S - S * a) * B * P) =
      -operatorTrace (B * (a * S - S * a) * A * P)) :
    IsTraceClass (A * (a * S - S * a) * B * P) ∧
      IsTraceClass ((F * (a * S - S * a) * F) * (B * P * A - A * P * B)) ∧
      operatorTrace ((F * (a * S - S * a) * F) * (B * P * A - A * P * B)) =
        2 * operatorTrace (A * (a * S - S * a) * B * P) := by
  let E := F * (a * S - S * a) * F
  have hEB := hilbertSchmidt_mul_isTraceClass hE hBP
  have hEA := hilbertSchmidt_mul_isTraceClass hE hAP
  change IsTraceClass (E * (B * P)) at hEB
  change IsTraceClass (E * (A * P)) at hEA
  have h₁ : IsTraceClass (E * (B * P * A)) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hEB.comp_right A
  have h₂ : IsTraceClass (E * (A * P * B)) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hEA.comp_right B
  have he₁ : A * (E * (B * P)) = A * (a * S - S * a) * B * P := by
    dsimp only [E]
    simp only [← mul_assoc, hAF]
    simp only [mul_assoc, hFB]
  have he₂ : B * (E * (A * P)) = B * (a * S - S * a) * A * P := by
    dsimp only [E]
    simp only [← mul_assoc, hBF]
    simp only [mul_assoc, hFA]
  have ht₁ : operatorTrace (E * (B * P * A)) =
      operatorTrace (A * (a * S - S * a) * B * P) := by
    have ht := operatorTrace_cyclic hEB A
    simp only [← ContinuousLinearMap.mul_def] at ht
    calc
      _ = operatorTrace (A * (E * (B * P))) := by
        simpa only [mul_assoc] using ht.symm
      _ = _ := by rw [he₁]
  have ht₂ : operatorTrace (E * (A * P * B)) =
      operatorTrace (B * (a * S - S * a) * A * P) := by
    have ht := operatorTrace_cyclic hEA B
    simp only [← ContinuousLinearMap.mul_def] at ht
    calc
      _ = operatorTrace (B * (E * (A * P))) := by
        simpa only [mul_assoc] using ht.symm
      _ = _ := by rw [he₂]
  refine ⟨he₁ ▸ hEB.comp_left A, ?_, ?_⟩
  · rw [mul_sub]
    exact h₁.sub h₂
  · change operatorTrace (E * (B * P * A - A * P * B)) = _
    rw [mul_sub, operatorTrace_sub h₁ h₂, ht₁, ht₂]
    rw [← neg_eq_iff_eq_neg.mpr hswap]
    ring

theorem supportedMixedEdge_trace_norm_le
    (P S a F A B : H →L[ℂ] H)
    (hAF : A * F = A) (hFB : F * B = B)
    (hBF : B * F = B) (hFA : F * A = A) (hAB : A * B = B * A)
    (hAP : IsHilbertSchmidt (A * P)) (hBP : IsHilbertSchmidt (B * P))
    (hA : IsHilbertSchmidt (A * P - P * A))
    (hB : IsHilbertSchmidt (B * P - P * B))
    (hE : IsHilbertSchmidt (F * (a * S - S * a) * F))
    (hswap : operatorTrace (A * (a * S - S * a) * B * P) =
      -operatorTrace (B * (a * S - S * a) * A * P)) :
    IsTraceClass (A * (a * S - S * a) * B * P) ∧
      ‖operatorTrace (A * (a * S - S * a) * B * P)‖ ≤
        hilbertSchmidtNorm (F * (a * S - S * a) * F) *
          (‖A‖ * hilbertSchmidtNorm (B * P - P * B) +
            ‖B‖ * hilbertSchmidtNorm (A * P - P * A)) / 2 := by
  have hs := supportedMixedEdge_trace_symmetrized P S a F A B
    hAF hFB hBF hFA hAP hBP hE hswap
  have hv := projection_displacement_path_hilbertSchmidt P A B hAB hA hB
  have hn := ((norm_operatorTrace_le_traceNorm hs.2.1).trans
    (traceNorm_hilbertSchmidt_mul_le hE hv.1)).trans
      (mul_le_mul_of_nonneg_left hv.2 (hilbertSchmidtNorm_nonneg _))
  rw [hs.2.2, norm_mul] at hn
  norm_num only [Complex.norm_ofNat] at hn
  exact ⟨hs.1, by linarith only [hn]⟩

end HighDimensionalNeumannPolya
