module

public import HighDimensionalNeumannPolya.ConvexCyclicVariationTrace

/-!
The four actual terms in the relative trace derivative. Trace linearity
and cyclic rotation are used only after trace finiteness is established.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem relativeVariation_trace_bound {P F G V M : H →L[ℂ] H}
    (hPP : P * P = P) (hM : IsTraceClass (P * M * P))
    {z : ℂ} {K L Q R : ℝ}
    (h₁ : IsTraceClass ((F - G * P) * (V - M * P)))
    (hn₁ : ‖operatorTrace ((F - G * P) * (V - M * P))‖ ≤ K)
    (h₂ : IsTraceClass (G * P * (V - M * P)))
    (hn₂ : ‖operatorTrace (G * P * (V - M * P))‖ ≤ L)
    (h₃ : IsTraceClass (F * (1 - P) * M * P))
    (hn₃ : ‖operatorTrace (F * (1 - P) * M * P)‖ ≤ Q)
    (hn₄ : ‖operatorTrace (P * M * P * F * P) - z‖ ≤ R) :
    IsTraceClass (F * V) ∧ ‖operatorTrace (F * V) - z‖ ≤ K + L + Q + R := by
  have hW := hM.comp_left (F * P)
  change IsTraceClass (F * P * (P * M * P)) at hW
  have heW : F * P * (P * M * P) = F * P * M * P := by
    simp only [mul_assoc, ← mul_assoc P P, hPP]
  rw [heW] at hW
  have hcyc := operatorTrace_cyclic hM (F * P)
  change operatorTrace (F * P * (P * M * P)) = operatorTrace (P * M * P * (F * P)) at hcyc
  rw [heW] at hcyc
  have he : F * V = (F - G * P) * (V - M * P) + G * P * (V - M * P) +
      F * (1 - P) * M * P + F * P * M * P := by noncomm_ring
  have hclass := ((h₁.add h₂).add h₃).add hW
  refine ⟨he ▸ hclass, ?_⟩
  rw [he, operatorTrace_add ((h₁.add h₂).add h₃) hW,
    operatorTrace_add (h₁.add h₂) h₃, operatorTrace_add h₁ h₂, hcyc]
  rw [show ((operatorTrace ((F - G * P) * (V - M * P)) +
      operatorTrace (G * P * (V - M * P))) + operatorTrace (F * (1 - P) * M * P) +
      operatorTrace (P * M * P * (F * P))) - z =
    (operatorTrace ((F - G * P) * (V - M * P)) +
      operatorTrace (G * P * (V - M * P))) + operatorTrace (F * (1 - P) * M * P) +
      (operatorTrace (P * M * P * F * P) - z) by simp only [mul_assoc]; abel]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add hn₁ hn₂) hn₃) hn₄)

end HighDimensionalNeumannPolya
