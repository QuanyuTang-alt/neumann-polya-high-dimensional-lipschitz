module

public import HighDimensionalNeumannPolya.PrefixMixedTrace

/-!
Distinguished prefixes with an open final endpoint. The terminal
multiplier is merged before taking its commutator, preserving the small
marked factor even though the word does not end in a projection.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {α β : Type*}

def prefixOpenHilbertSchmidtBudget (advance : α → β → α) (C : α → ℝ)
    (letter : β → ProjectionLetter H) (z : α) (us : List β) (v : β) : ℝ :=
  (prefixHilbertSchmidtBudget advance C letter z us +
    C (us.foldl advance z) + C z * projectionProductBudget (us.map letter)) *
      (letter v).bound + C (advance (us.foldl advance z) v)

omit [CompleteSpace H] [SeparableSpace H] in
theorem prefixOpenHilbertSchmidtBudget_nonneg
    (advance : α → β → α) (C : α → ℝ) (hC : ∀ z, 0 ≤ C z)
    (letter : β → ProjectionLetter H) (z : α) (us : List β) (v : β) :
    0 ≤ prefixOpenHilbertSchmidtBudget advance C letter z us v := by
  exact add_nonneg
    (mul_nonneg (add_nonneg
      (add_nonneg (prefixHilbertSchmidtBudget_nonneg advance C hC letter z us) (hC _))
      (mul_nonneg (hC z) (projectionProductBudget_nonneg _))) (letter v).bound.coe_nonneg)
    (hC _)

theorem projectionPrefix_open_reduction (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (M : α → H →L[ℂ] H) (advance : α → β → α) (C : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (letter : β → ProjectionLetter H) (us : List β) (v : β)
    (hmerge : ∀ z u, u ∈ us → M (advance z u) = M z * (letter u).operator)
    (hlast : ∀ z, M (advance z v) = M z * (letter v).operator)
    (hmarked : ∀ z, IsHilbertSchmidt (M z * P - P * M z) ∧
      hilbertSchmidtNorm (M z * P - P * M z) ≤ η * C z * Real.sqrt B)
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B (letter u))
    (hv : ‖(letter v).operator‖ ≤ (letter v).bound) (z : α) :
    IsHilbertSchmidt
      (M z * projectionWord P (us.map letter) * (letter v).operator -
        M (advance (us.foldl advance z) v) * P) ∧
      hilbertSchmidtNorm
        (M z * projectionWord P (us.map letter) * (letter v).operator -
          M (advance (us.foldl advance z) v) * P) ≤
            η * prefixOpenHilbertSchmidtBudget advance C letter z us v * Real.sqrt B := by
  let Y := projectionWord P (us.map letter)
  let final := us.foldl advance z
  have hr := projectionPrefix_reduction P hP hnP hB hη M advance C hC
    letter us hmerge hmarked hc z
  have hefree := projectionPrefix_freeProduct M advance letter us hmerge z
  have hred : IsHilbertSchmidt (P * M z * Y - P * M final) := by
    simpa only [hefree] using hr.2.1
  have hnred : hilbertSchmidtNorm (P * M z * Y - P * M final) ≤
      η * (prefixHilbertSchmidtBudget advance C letter z us + C final) * Real.sqrt B := by
    simpa only [hefree] using hr.2.2.2
  have hY : ‖Y‖ ≤ projectionProductBudget (us.map letter) := by
    exact projectionWord_norm_le P hnP _ (by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      exact hc w hw)
  have hYP : P * Y = Y := projectionWord_left P hP _
  have he :
      M z * Y * (letter v).operator - M (advance final v) * P =
        (P * M z * Y - P * M final) * (letter v).operator +
          (M z * P - P * M z) * Y * (letter v).operator -
            (M (advance final v) * P - P * M (advance final v)) := by
    rw [hlast]
    simp only [sub_mul, ← mul_assoc]
    rw [mul_assoc (M z) P Y, hYP]
    noncomm_ring
  have h₁ : IsHilbertSchmidt
      ((P * M z * Y - P * M final) * (letter v).operator) := hred.comp_right _
  have h₂ : IsHilbertSchmidt
      ((M z * P - P * M z) * Y * (letter v).operator) :=
    ((hmarked z).1.comp_right Y).comp_right _
  have hn₁ : hilbertSchmidtNorm
      ((P * M z * Y - P * M final) * (letter v).operator) ≤
        η * (prefixHilbertSchmidtBudget advance C letter z us + C final) *
          (letter v).bound * Real.sqrt B := by
    calc
      _ ≤ ‖(letter v).operator‖ * hilbertSchmidtNorm (P * M z * Y - P * M final) :=
        hilbertSchmidtNorm_comp_right_le hred _
      _ ≤ (letter v).bound *
          (η * (prefixHilbertSchmidtBudget advance C letter z us + C final) * Real.sqrt B) :=
        mul_le_mul hv hnred (hilbertSchmidtNorm_nonneg _) (letter v).bound.coe_nonneg
      _ = _ := by ring
  have hn₂ : hilbertSchmidtNorm
      ((M z * P - P * M z) * Y * (letter v).operator) ≤
        η * C z * projectionProductBudget (us.map letter) *
          (letter v).bound * Real.sqrt B := by
    calc
      _ ≤ ‖(letter v).operator‖ * hilbertSchmidtNorm ((M z * P - P * M z) * Y) :=
        hilbertSchmidtNorm_comp_right_le ((hmarked z).1.comp_right Y) _
      _ ≤ ‖(letter v).operator‖ *
          (‖Y‖ * hilbertSchmidtNorm (M z * P - P * M z)) :=
        mul_le_mul_of_nonneg_left
          (hilbertSchmidtNorm_comp_right_le (hmarked z).1 Y) (norm_nonneg _)
      _ ≤ (letter v).bound *
          (projectionProductBudget (us.map letter) * (η * C z * Real.sqrt B)) :=
        mul_le_mul hv
          (mul_le_mul hY (hmarked z).2 (hilbertSchmidtNorm_nonneg _)
            (projectionProductBudget_nonneg _))
          (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))
          (letter v).bound.coe_nonneg
      _ = _ := by ring
  rw [he]
  refine ⟨(h₁.add h₂).sub (hmarked _).1, ?_⟩
  exact ((hilbertSchmidtNorm_sub_le (h₁.add h₂) (hmarked _).1).trans
    (add_le_add (hilbertSchmidtNorm_add_le h₁ h₂) le_rfl)).trans
      ((add_le_add (add_le_add hn₁ hn₂) (hmarked _).2).trans_eq
        (by unfold prefixOpenHilbertSchmidtBudget; dsimp only [final]; ring))

end HighDimensionalNeumannPolya
