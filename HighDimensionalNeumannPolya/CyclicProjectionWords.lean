module

public import HighDimensionalNeumannPolya.PrefixProjectionWords

/-!
Rotate a distinguished corner only after proving it trace class.
All finite words start and end in the actual position projection.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem projectionWord_insert_trace_cyclic
    (P D F : H →L[ℂ] H) (hP : P * P = P)
    (hD : IsTraceClass (P * D * P)) (us vs : List (ProjectionLetter H)) :
    IsTraceClass (P * F * projectionWord P us * D * projectionWord P vs) ∧
      IsTraceClass (P * D * projectionWord P vs * F * projectionWord P us) ∧
      operatorTrace (P * F * projectionWord P us * D * projectionWord P vs) =
        operatorTrace (P * D * projectionWord P vs * F * projectionWord P us) := by
  let U := projectionWord P us
  let V := projectionWord P vs
  have hUP : U * P = U := projectionWord_right P hP us
  have hPV : P * V = V := projectionWord_left P hP vs
  have hVP : V * P = V := projectionWord_right P hP vs
  have hUL (X : H →L[ℂ] H) : U * (P * X) = U * X := by rw [← mul_assoc, hUP]
  have hVL (X : H →L[ℂ] H) : V * (P * X) = V * X := by rw [← mul_assoc, hVP]
  have he₁ : (P * F * U) * ((P * D * P) * V) = P * F * U * D * V := by
    simp only [mul_assoc, hPV, hUL]
  have he₂ : ((P * D * P) * V) * (P * F * U) = P * D * V * F * U := by
    simp only [mul_assoc, hPV, hVL]
  have hDV := hD.comp_right V
  have h₁ := hDV.comp_left (P * F * U)
  have h₂ := hDV.comp_right (P * F * U)
  have ht := operatorTrace_cyclic hDV (P * F * U)
  change operatorTrace ((P * F * U) * ((P * D * P) * V)) =
    operatorTrace (((P * D * P) * V) * (P * F * U)) at ht
  rw [he₁, he₂] at ht
  exact ⟨he₁ ▸ h₁, he₂ ▸ h₂, ht⟩

end HighDimensionalNeumannPolya
