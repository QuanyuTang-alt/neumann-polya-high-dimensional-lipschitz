module

public import HighDimensionalNeumannPolya.ProjectionWords

/-!
Left-to-right merges of a distinguished multiplier. Every error pairs
its commutator with the next letter. A common small factor in all
distinguished prefixes survives without any bound on their operator norms.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem projectionWord_left (P : H →L[ℂ] H) (hP : P * P = P)
    (us : List (ProjectionLetter H)) : P * projectionWord P us = projectionWord P us := by
  cases us with
  | nil => exact hP
  | cons u us => simp only [projectionWord, ← mul_assoc, hP]

theorem projectionWord_right (P : H →L[ℂ] H) (hP : P * P = P)
    (us : List (ProjectionLetter H)) : projectionWord P us * P = projectionWord P us := by
  induction us with
  | nil => exact hP
  | cons u us ih => simp only [projectionWord, mul_assoc, ih]

theorem projectionWord_norm_le (P : H →L[ℂ] H) (hnP : ‖P‖ ≤ 1)
    {B : ℝ} (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u) :
    ‖projectionWord P us‖ ≤ projectionProductBudget us := by
  induction us with
  | nil => exact hnP
  | cons u us ih =>
    have hu := hc u (by simp)
    have ht := ih (fun v hv => hc v (by simp [hv]))
    have hPu : ‖P * u.operator‖ ≤ u.bound :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hnP (norm_nonneg _)).trans
        (by simpa only [one_mul] using hu.1))
    exact (norm_mul_le _ _).trans
      (mul_le_mul hPu ht (norm_nonneg _) u.bound.coe_nonneg)

def projectionPrefixDefect (P M : H →L[ℂ] H) (us : List (ProjectionLetter H)) :
    H →L[ℂ] H :=
  P * M * projectionWord P us - P * (M * projectionFreeProduct us) * P

theorem projectionPrefixDefect_nil (P M : H →L[ℂ] H) :
    projectionPrefixDefect P M [] = 0 := by
  simp only [projectionPrefixDefect, projectionWord, projectionFreeProduct, mul_one, sub_self]

theorem projectionPrefixDefect_cons (P M : H →L[ℂ] H) (hP : P * P = P)
    (u : ProjectionLetter H) (us : List (ProjectionLetter H)) :
    projectionPrefixDefect P M (u :: us) =
      projectionPrefixDefect P (M * u.operator) us -
        crossChannelProduct P M u.operator * projectionWord P us := by
  have hy := projectionWord_left P hP us
  simp only [projectionPrefixDefect, projectionWord, projectionFreeProduct, crossChannelProduct]
  noncomm_ring
  simp only [hy]
  abel

variable {α β : Type*}

def prefixTraceBudget (advance : α → β → α) (C : α → ℝ)
    (letter : β → ProjectionLetter H) : α → List β → ℝ
  | _, [] => 0
  | z, u :: us => C z * (letter u).commutatorBound *
      projectionProductBudget (us.map letter) + prefixTraceBudget advance C letter (advance z u) us

def prefixHilbertSchmidtBudget (advance : α → β → α) (C : α → ℝ)
    (letter : β → ProjectionLetter H) : α → List β → ℝ
  | _, [] => 0
  | z, u :: us => C z * (letter u).bound *
      projectionProductBudget (us.map letter) +
        prefixHilbertSchmidtBudget advance C letter (advance z u) us

theorem prefixTraceBudget_nonneg (advance : α → β → α) (C : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (letter : β → ProjectionLetter H) (z : α) (us : List β) :
    0 ≤ prefixTraceBudget advance C letter z us := by
  induction us generalizing z with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg
      (mul_nonneg (mul_nonneg (hC z) (letter u).commutatorBound.coe_nonneg)
        (projectionProductBudget_nonneg _)) (ih _)

theorem prefixHilbertSchmidtBudget_nonneg (advance : α → β → α) (C : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (letter : β → ProjectionLetter H) (z : α) (us : List β) :
    0 ≤ prefixHilbertSchmidtBudget advance C letter z us := by
  induction us generalizing z with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg (hC z) (letter u).bound.coe_nonneg)
      (projectionProductBudget_nonneg _)) (ih _)

theorem projectionPrefix_freeProduct (M : α → H →L[ℂ] H) (advance : α → β → α)
    (letter : β → ProjectionLetter H) (us : List β)
    (hmerge : ∀ z u, u ∈ us → M (advance z u) = M z * (letter u).operator) (z : α) :
    M z * projectionFreeProduct (us.map letter) = M (us.foldl advance z) := by
  induction us generalizing z with
  | nil => simp only [List.map_nil, projectionFreeProduct, mul_one, List.foldl_nil]
  | cons u us ih =>
    simp only [List.map_cons, projectionFreeProduct, List.foldl_cons]
    rw [← mul_assoc, ← hmerge z u (by simp)]
    exact ih (fun s v hv => hmerge s v (by simp [hv])) _

variable [CompleteSpace H] [SeparableSpace H]

theorem projectionPrefixDefect_estimates (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (M : α → H →L[ℂ] H) (advance : α → β → α) (C : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (letter : β → ProjectionLetter H) (us : List β)
    (hmerge : ∀ z u, u ∈ us → M (advance z u) = M z * (letter u).operator)
    (hmarked : ∀ z, IsHilbertSchmidt (M z * P - P * M z) ∧
      hilbertSchmidtNorm (M z * P - P * M z) ≤ η * C z * Real.sqrt B)
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B (letter u)) (z : α) :
    IsHilbertSchmidt (projectionPrefixDefect P (M z) (us.map letter)) ∧
      hilbertSchmidtNorm (projectionPrefixDefect P (M z) (us.map letter)) ≤
        η * prefixHilbertSchmidtBudget advance C letter z us * Real.sqrt B ∧
      IsTraceClass (projectionPrefixDefect P (M z) (us.map letter)) ∧
        traceNorm (projectionPrefixDefect P (M z) (us.map letter)) ≤
          η * prefixTraceBudget advance C letter z us * B := by
  induction us generalizing z with
  | nil =>
    simp only [List.map_nil, projectionPrefixDefect_nil, prefixHilbertSchmidtBudget,
      prefixTraceBudget, mul_zero, zero_mul, traceNorm_zero, hilbertSchmidtNorm,
      hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero]
    exact ⟨isHilbertSchmidt_zero, le_rfl, isTraceClass_zero, le_rfl⟩
  | cons u us ih =>
    have hu := hc u (by simp)
    have hm := hmarked z
    have ht : ∀ v ∈ us, ProjectionLetterControlled P B (letter v) :=
      fun v hv => hc v (by simp [hv])
    have ht' : ∀ v ∈ us.map letter, ProjectionLetterControlled P B v := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ht w hw
    obtain ⟨hdh, hdhn, hdt, hdtn⟩ := ih
      (fun s v hv => hmerge s v (by simp [hv])) ht (advance z u)
    have he : projectionPrefixDefect P (M z) ((u :: us).map letter) =
        projectionPrefixDefect P (M (advance z u)) (us.map letter) -
          crossChannelProduct P (M z) (letter u).operator * projectionWord P (us.map letter) := by
      rw [List.map_cons, projectionPrefixDefect_cons P (M z) hP,
        ← hmerge z u (by simp)]
    have hcrossH := crossChannelProduct_isHilbertSchmidt_left hP hm.1
      (C := (letter u).operator)
    have hcrossT := crossChannelProduct_isTraceClass hP hm.1 hu.2.1
    have hy := projectionWord_norm_le P hnP (us.map letter) ht'
    have hsmall : 0 ≤ η * C z * Real.sqrt B :=
      mul_nonneg (mul_nonneg hη (hC z)) (Real.sqrt_nonneg _)
    refine ⟨he ▸ hdh.sub (hcrossH.comp_right _), ?_,
      he ▸ hdt.sub (hcrossT.comp_right _), ?_⟩
    · rw [he]
      apply (hilbertSchmidtNorm_sub_le hdh (hcrossH.comp_right _)).trans
      have hx := (hilbertSchmidtNorm_comp_right_le hcrossH
        (projectionWord P (us.map letter))).trans
          (mul_le_mul hy
            ((crossChannelProduct_hilbertSchmidtNorm_left_le hP hnP hm.1).trans
              (mul_le_mul hu.1 hm.2 (hilbertSchmidtNorm_nonneg _) (letter u).bound.coe_nonneg))
                (hilbertSchmidtNorm_nonneg _) (projectionProductBudget_nonneg _))
      apply (add_le_add hdhn hx).trans_eq
      dsimp only [prefixHilbertSchmidtBudget]
      ring
    · rw [he]
      apply (traceNorm_sub_le hdt (hcrossT.comp_right _)).trans
      have hx := (traceNorm_comp_right_le hcrossT
        (projectionWord P (us.map letter))).trans
          (mul_le_mul hy
            ((crossChannelProduct_traceNorm_le hP hnP hm.1 hu.2.1).trans
              (mul_le_mul hm.2 hu.2.2 (hilbertSchmidtNorm_nonneg _) hsmall))
                ENNReal.toReal_nonneg (projectionProductBudget_nonneg _))
      apply (add_le_add hdtn hx).trans_eq
      dsimp only [prefixTraceBudget]
      calc
        _ = η * prefixTraceBudget advance C letter (advance z u) us * B +
            η * C z * (letter u).commutatorBound *
              projectionProductBudget (us.map letter) * Real.sqrt B ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hB]; ring

theorem projectionPrefix_relativeTrace (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (M : α → H →L[ℂ] H) (advance : α → β → α) (C : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (letter : β → ProjectionLetter H) (us : List β)
    (hmerge : ∀ z u, u ∈ us → M (advance z u) = M z * (letter u).operator)
    (hmarked : ∀ z, IsHilbertSchmidt (M z * P - P * M z) ∧
      hilbertSchmidtNorm (M z * P - P * M z) ≤ η * C z * Real.sqrt B)
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B (letter u)) (z : α)
    (hfree : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * P)) :
    IsTraceClass (P * M z * projectionWord P (us.map letter)) ∧
      ‖operatorTrace (P * M z * projectionWord P (us.map letter)) -
        operatorTrace (P * (M z * projectionFreeProduct (us.map letter)) * P)‖ ≤
          η * prefixTraceBudget advance C letter z us * B := by
  have h := projectionPrefixDefect_estimates P hP hnP hB hη M advance C hC
    letter us hmerge hmarked hc z
  have he : P * M z * projectionWord P (us.map letter) =
      projectionPrefixDefect P (M z) (us.map letter) +
        P * (M z * projectionFreeProduct (us.map letter)) * P := by
    simp only [projectionPrefixDefect, sub_add_cancel]
  refine ⟨he ▸ h.2.2.1.add hfree, ?_⟩
  rw [he, operatorTrace_add h.2.2.1 hfree, add_sub_cancel_right]
  exact (norm_operatorTrace_le_traceNorm h.2.2.1).trans h.2.2.2

end HighDimensionalNeumannPolya
