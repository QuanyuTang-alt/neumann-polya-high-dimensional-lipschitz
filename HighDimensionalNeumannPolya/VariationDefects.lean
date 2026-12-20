module

public import HighDimensionalNeumannPolya.ConvexOperatorDerivatives
public import HighDimensionalNeumannPolya.OperatorNormTriangles
public import HighDimensionalNeumannPolya.LinearTraceFactors

/-!
Adjoints of open defects and the middle marked factor of a differentiated
three-weight numerator. The estimates use the same relative heat scale.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem hilbertSchmidt_relative_add {A D : H →L[ℂ] H} {B c e : ℝ}
    (hA : IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤ c * Real.sqrt B)
    (hD : IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤ e * Real.sqrt B) :
    IsHilbertSchmidt (A + D) ∧ hilbertSchmidtNorm (A + D) ≤ (c + e) * Real.sqrt B :=
  ⟨hA.1.add hD.1, ((hilbertSchmidtNorm_add_le hA.1 hD.1).trans
    (add_le_add hA.2 hD.2)).trans_eq (by ring)⟩

omit [CompleteSpace H] in
theorem hilbertSchmidt_relative_sub {A D : H →L[ℂ] H} {B c e : ℝ}
    (hA : IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤ c * Real.sqrt B)
    (hD : IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤ e * Real.sqrt B) :
    IsHilbertSchmidt (A - D) ∧ hilbertSchmidtNorm (A - D) ≤ (c + e) * Real.sqrt B :=
  ⟨hA.1.sub hD.1, ((hilbertSchmidtNorm_sub_le hA.1 hD.1).trans
    (add_le_add hA.2 hD.2)).trans_eq (by ring)⟩

theorem adjoint_openDefect_control {P C X : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint C) {B c e : ℝ}
    (hX : IsHilbertSchmidt (X - C * P) ∧
      hilbertSchmidtNorm (X - C * P) ≤ c * Real.sqrt B)
    (hc : IsHilbertSchmidt (C * P - P * C) ∧
      hilbertSchmidtNorm (C * P - P * C) ≤ e * Real.sqrt B) :
    IsHilbertSchmidt (X.adjoint - C * P) ∧
      hilbertSchmidtNorm (X.adjoint - C * P) ≤ (c + e) * Real.sqrt B := by
  have he : X.adjoint - C * P =
      (X - C * P).adjoint - (C * P - P * C) := by
    change X.adjoint - C * P =
      (X - C.comp P).adjoint - (C * P - P * C)
    rw [map_sub, ContinuousLinearMap.adjoint_comp, hP.adjoint_eq, hC.adjoint_eq]
    change X.adjoint - C * P = (X.adjoint - P * C) - (C * P - P * C)
    abel
  have hn : hilbertSchmidtNorm (X - C * P).adjoint ≤ c * Real.sqrt B := by
    rw [hilbertSchmidtNorm_adjoint]
    exact hX.2
  rw [he]
  exact hilbertSchmidt_relative_sub ⟨hX.1.adjoint, hn⟩ hc

theorem middleFactor_openDefect_control {P U D : H →L[ℂ] H}
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) {B b c e : ℝ} (hb : 0 ≤ b) (hnU : ‖U‖ ≤ b)
    (hc : IsHilbertSchmidt (D * P - P * D) ∧
      hilbertSchmidtNorm (D * P - P * D) ≤ c * Real.sqrt B)
    (hD : IsHilbertSchmidt (D * P * U - D * U * P) ∧
      hilbertSchmidtNorm (D * P * U - D * U * P) ≤ e * Real.sqrt B) :
    IsHilbertSchmidt (U * P * D * P * U - U * D * U * P) ∧
      hilbertSchmidtNorm (U * P * D * P * U - U * D * U * P) ≤
        (b ^ 2 * c + b * e) * Real.sqrt B := by
  let Q := D * P - P * D
  have hQ : IsHilbertSchmidt Q := hc.1
  have h₁ : IsHilbertSchmidt (U * (-Q) * P * U) :=
    ((hQ.neg.comp_left U).comp_right P).comp_right U
  have hn₁ : hilbertSchmidtNorm (U * (-Q) * P * U) ≤ b ^ 2 * c * Real.sqrt B := by
    calc
      _ ≤ ‖U‖ * hilbertSchmidtNorm (U * (-Q) * P) :=
        hilbertSchmidtNorm_comp_right_le ((hQ.neg.comp_left U).comp_right P) U
      _ ≤ ‖U‖ * hilbertSchmidtNorm (U * (-Q)) :=
        mul_le_mul_of_nonneg_left
          (hilbertSchmidtNorm_mul_contraction_right (hQ.neg.comp_left U) hnP) (norm_nonneg _)
      _ ≤ ‖U‖ * (‖U‖ * hilbertSchmidtNorm (-Q)) :=
        mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hQ.neg U) (norm_nonneg _)
      _ = ‖U‖ * (‖U‖ * hilbertSchmidtNorm Q) := by rw [hilbertSchmidtNorm_neg]
      _ ≤ b * (b * (c * Real.sqrt B)) :=
        mul_le_mul hnU
          (mul_le_mul hnU hc.2 (hilbertSchmidtNorm_nonneg _) hb)
          (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)) hb
      _ = _ := by ring
  have hn₂ : hilbertSchmidtNorm (U * (D * P * U - D * U * P)) ≤ b * e * Real.sqrt B :=
    ((hilbertSchmidtNorm_comp_left_le hD.1 U).trans
      (mul_le_mul hnU hD.2 (hilbertSchmidtNorm_nonneg _) hb)).trans_eq (by ring)
  have he : U * P * D * P * U - U * D * U * P =
      U * (-Q) * P * U + U * (D * P * U - D * U * P) := by
    have hP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
    dsimp only [Q]
    simp only [neg_sub, mul_sub, sub_mul, mul_assoc, hP]
    noncomm_ring
  rw [he]
  exact hilbertSchmidt_relative_add ⟨h₁, hn₁⟩ ⟨hD.1.comp_left U, hn₂⟩

end HighDimensionalNeumannPolya
