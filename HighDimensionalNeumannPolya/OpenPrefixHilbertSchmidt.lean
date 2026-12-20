module

public import HighDimensionalNeumannPolya.OpenPrefixMixedTrace

/-!
The marked Hilbert--Schmidt gain survives an entire open projection
prefix. Moving its terminal projection retains the commutator term.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem openPrefix_hilbertSchmidt_le (P A F D E : H →L[ℂ] H)
    (hnP : ‖P‖ ≤ 1) {B η c b k r : ℝ}
    (_hη : 0 ≤ η) (_hc : 0 ≤ c) (_hb : 0 ≤ b) (hk : 0 ≤ k)
    (hred : IsHilbertSchmidt (A - F * P))
    (hnred : hilbertSchmidtNorm (A - F * P) ≤ η * c * Real.sqrt B)
    (hcomm : IsHilbertSchmidt (F * P - P * F))
    (hncomm : hilbertSchmidtNorm (F * P - P * F) ≤ η * b * Real.sqrt B)
    (hnD : ‖D‖ ≤ k) (hnE : ‖E‖ ≤ 1)
    (hS : IsHilbertSchmidt (F * D * E))
    (hnS : hilbertSchmidtNorm (F * D * E) ≤ Real.sqrt η * r * Real.sqrt B) :
    IsHilbertSchmidt (A * D * E) ∧
      hilbertSchmidtNorm (A * D * E) ≤
        (η * ((c + b) * k) + Real.sqrt η * r) * Real.sqrt B := by
  let C := (A - F * P) + (F * P - P * F)
  have hC : IsHilbertSchmidt C := hred.add hcomm
  have hnC : hilbertSchmidtNorm C ≤ η * (c + b) * Real.sqrt B :=
    ((hilbertSchmidtNorm_add_le hred hcomm).trans (add_le_add hnred hncomm)).trans_eq (by ring)
  have hnDE : ‖D * E‖ ≤ k :=
    (norm_mul_le _ _).trans ((mul_le_mul hnD hnE (norm_nonneg _) hk).trans_eq (mul_one _))
  have herror := hC.comp_right (D * E)
  have hnerror : hilbertSchmidtNorm (C * (D * E)) ≤ η * (c + b) * k * Real.sqrt B := by
    exact ((hilbertSchmidtNorm_comp_right_le hC (D * E)).trans
      (mul_le_mul hnDE hnC (hilbertSchmidtNorm_nonneg _) hk)).trans_eq (by ring)
  have hmain := hS.comp_left P
  have hnmain : hilbertSchmidtNorm (P * (F * D * E)) ≤ Real.sqrt η * r * Real.sqrt B :=
    (hilbertSchmidtNorm_mul_contraction_left hS hnP).trans hnS
  have he : A * D * E = C * (D * E) + P * (F * D * E) := by
    dsimp only [C]
    noncomm_ring
  refine ⟨he ▸ herror.add hmain, ?_⟩
  rw [he]
  exact ((hilbertSchmidtNorm_add_le herror hmain).trans
    (add_le_add hnerror hnmain)).trans_eq (by ring)

end HighDimensionalNeumannPolya
