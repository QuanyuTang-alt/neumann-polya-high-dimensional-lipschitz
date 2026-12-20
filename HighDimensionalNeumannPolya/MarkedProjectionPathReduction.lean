module

public import HighDimensionalNeumannPolya.ProjectionPathBudgetAppend

/-!
Open paths merged from a selected multiplier. Every intermediate
multiplier retains the selected factor. Only the commutators of these
actual intermediate products enter the bound; the norms of the other
letters contribute the finite product budget.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ProjectionPathNormControlled : ProjectionPathFactor H → Prop
  | .letter u => ‖u.operator‖ ≤ u.bound
  | .projection => True

theorem projectionPathWord_norm_le_of_bounds (P : H →L[ℂ] H) (hnP : ‖P‖ ≤ 1)
    (us : List (ProjectionPathFactor H))
    (hn : ∀ u ∈ us, ProjectionPathNormControlled u) :
    ‖projectionPathWord P us‖ ≤ projectionPathProductBudget us := by
  induction us with
  | nil =>
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | cons u us ih =>
    have ht := ih (fun v hv => hn v (List.mem_cons_of_mem u hv))
    cases u with
    | letter u =>
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hn (.letter u) List.mem_cons_self) ht
          (norm_nonneg _) u.bound.coe_nonneg)
    | projection =>
      exact (norm_mul_le _ _).trans
        ((mul_le_mul hnP ht (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

def projectionPathTerminal (P : H →L[ℂ] H) (us : List (ProjectionPathFactor H)) :
    H →L[ℂ] H :=
  if projectionPathHasProjection us then P else 1

theorem projectionPathTerminal_letter (P : H →L[ℂ] H) (u : ProjectionLetter H)
    (us : List (ProjectionPathFactor H)) :
    projectionPathTerminal P (.letter u :: us) = projectionPathTerminal P us := rfl

theorem projectionPathTerminal_projection (P : H →L[ℂ] H)
    (us : List (ProjectionPathFactor H)) :
    projectionPathTerminal P (.projection :: us) = P := rfl

theorem projectionPathProductBudget_reverse (us : List (ProjectionPathFactor H)) :
    projectionPathProductBudget us.reverse = projectionPathProductBudget us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.reverse_cons, projectionPathProductBudget_append, ih]
    cases u <;> simp only [projectionPathProductBudget, mul_one, mul_comm]

theorem projectionPathTerminal_norm_le (P : H →L[ℂ] H) (hnP : ‖P‖ ≤ 1)
    (us : List (ProjectionPathFactor H)) :
    ‖projectionPathTerminal P us‖ ≤ 1 := by
  cases hp : projectionPathHasProjection us with
  | false =>
    simp only [projectionPathTerminal, hp, Bool.false_eq_true, ↓reduceIte]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | true => simpa only [projectionPathTerminal, hp, ↓reduceIte] using hnP

theorem projectionPathTerminal_mul_projection (P : H →L[ℂ] H) (hP : P * P = P)
    (us : List (ProjectionPathFactor H)) :
    projectionPathTerminal P us * P = P := by
  cases hp : projectionPathHasProjection us <;>
    simp only [projectionPathTerminal, hp, Bool.false_eq_true, ↓reduceIte, one_mul, hP]

theorem projection_mul_pathTerminal (P : H →L[ℂ] H) (hP : P * P = P)
    (us : List (ProjectionPathFactor H)) :
    P * projectionPathTerminal P us = P := by
  cases hp : projectionPathHasProjection us <;>
    simp only [projectionPathTerminal, hp, Bool.false_eq_true, ↓reduceIte, mul_one, hP]

def markedPathLeftBudget (C : ℕ → ℝ) : ℕ → List (ProjectionPathFactor H) → ℝ
  | _, [] => 0
  | k, .letter _ :: us => markedPathLeftBudget C (k + 1) us
  | k, .projection :: us => markedPathLeftBudget C (k + 1) us +
      C k * projectionPathProductBudget us

def markedPathRightBudget (C : ℕ → ℝ) : ℕ → List (ProjectionPathFactor H) → ℝ
  | _, [] => 0
  | k, .letter _ :: us => markedPathRightBudget C (k + 1) us
  | k, .projection :: us => markedPathRightBudget C (k + 1) us +
      C k * projectionPathProductBudget us + C (k + 1 + us.length)

theorem markedPathLeftBudget_nonneg (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (k : ℕ) (us : List (ProjectionPathFactor H)) :
    0 ≤ markedPathLeftBudget C k us := by
  induction us generalizing k with
  | nil => exact le_rfl
  | cons u us ih =>
    cases u with
    | letter u => exact ih (k + 1)
    | projection =>
      exact add_nonneg (ih _) (mul_nonneg (hC k) (projectionPathProductBudget_nonneg us))

theorem markedPathRightBudget_nonneg (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (k : ℕ) (us : List (ProjectionPathFactor H)) :
    0 ≤ markedPathRightBudget C k us := by
  induction us generalizing k with
  | nil => exact le_rfl
  | cons u us ih =>
    cases u with
    | letter u => exact ih (k + 1)
    | projection =>
      exact add_nonneg
        (add_nonneg (ih _) (mul_nonneg (hC k) (projectionPathProductBudget_nonneg us)))
        (hC _)

variable [CompleteSpace H]

theorem markedProjectionPath_left_reduction
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η : ℝ} (M : ℕ → H →L[ℂ] H) (C : ℕ → ℝ)
    (us : List (ProjectionPathFactor H)) (k : ℕ)
    (hmerge : ∀ n, (hn : n < us.length) →
      M (k + n + 1) = match us[n] with
        | .letter u => u.operator * M (k + n)
        | .projection => M (k + n))
    (hmarked : ∀ n, n ≤ us.length →
      IsHilbertSchmidt (M (k + n) * P - P * M (k + n)) ∧
        hilbertSchmidtNorm (M (k + n) * P - P * M (k + n)) ≤
          η * C (k + n) * Real.sqrt B)
    (hn : ∀ u ∈ us, ProjectionPathNormControlled u) :
    IsHilbertSchmidt
        (projectionPathWord P us.reverse * M k -
          M (k + us.length) * projectionPathTerminal P us) ∧
      hilbertSchmidtNorm
        (projectionPathWord P us.reverse * M k -
          M (k + us.length) * projectionPathTerminal P us) ≤
        η * markedPathLeftBudget C k us * Real.sqrt B := by
  induction us generalizing k with
  | nil =>
    simp only [List.reverse_nil, projectionPathWord, List.length_nil, Nat.add_zero,
      projectionPathTerminal, projectionPathHasProjection, Bool.false_eq_true,
      ↓reduceIte, one_mul, mul_one, sub_self, markedPathLeftBudget, mul_zero, zero_mul,
      hilbertSchmidtNorm, hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero]
    exact ⟨isHilbertSchmidt_zero, le_rfl⟩
  | cons u us ih =>
    have hstep := hmerge 0 (by simp only [List.length_cons]; omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hstep
    have htailMerge : ∀ n, (hn : n < us.length) →
        M (k + 1 + n + 1) = match us[n] with
          | .letter v => v.operator * M (k + 1 + n)
          | .projection => M (k + 1 + n) := by
      intro n hn
      have h := hmerge (n + 1) (by simp only [List.length_cons]; omega)
      change M (k + (n + 1) + 1) = match us[n] with
        | .letter v => v.operator * M (k + (n + 1))
        | .projection => M (k + (n + 1)) at h
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using h
    have htailMarked : ∀ n, n ≤ us.length →
        IsHilbertSchmidt (M (k + 1 + n) * P - P * M (k + 1 + n)) ∧
          hilbertSchmidtNorm (M (k + 1 + n) * P - P * M (k + 1 + n)) ≤
            η * C (k + 1 + n) * Real.sqrt B := by
      intro n hn
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using
        hmarked (n + 1) (by simp only [List.length_cons]; omega)
    have htailNorm : ∀ v ∈ us, ProjectionPathNormControlled v :=
      fun v hv => hn v (List.mem_cons_of_mem u hv)
    obtain ⟨hd, hdn⟩ := ih (k + 1) htailMerge htailMarked htailNorm
    have hend : k + (u :: us).length = k + 1 + us.length := by
      simp only [List.length_cons]; omega
    cases u with
    | letter u =>
      have hword : projectionPathWord P (ProjectionPathFactor.letter u :: us).reverse =
          projectionPathWord P us.reverse * u.operator := by
        rw [List.reverse_cons, projectionPathWord_append]
        simp only [projectionPathWord, mul_one]
      constructor
      · simpa only [hword, hend, mul_assoc, ← hstep,
          projectionPathTerminal_letter] using hd
      · simpa only [hword, hend, mul_assoc, ← hstep,
          projectionPathTerminal_letter, markedPathLeftBudget] using hdn
    | projection =>
      have hm := hmarked 0 (by simp only [List.length_cons]; omega)
      simp only [Nat.add_zero] at hm
      have hword : projectionPathWord P (ProjectionPathFactor.projection :: us).reverse =
          projectionPathWord P us.reverse * P := by
        rw [List.reverse_cons, projectionPathWord_append]
        simp only [projectionPathWord, mul_one]
      have he :
          projectionPathWord P (ProjectionPathFactor.projection :: us).reverse * M k -
            M (k + (ProjectionPathFactor.projection :: us).length) *
              projectionPathTerminal P (ProjectionPathFactor.projection :: us) =
          (projectionPathWord P us.reverse * M (k + 1) -
            M (k + 1 + us.length) * projectionPathTerminal P us) * P -
          projectionPathWord P us.reverse * (M k * P - P * M k) := by
        rw [hword, hend, hstep]
        rw [projectionPathTerminal_projection]
        noncomm_ring
        rw [projectionPathTerminal_mul_projection P hP us]
      have herr := hm.1.comp_left (projectionPathWord P us.reverse)
      refine ⟨he ▸ (hd.comp_right P).sub herr, ?_⟩
      rw [he]
      apply (hilbertSchmidtNorm_sub_le (hd.comp_right P) herr).trans
      have hwordNorm : ‖projectionPathWord P us.reverse‖ ≤ projectionPathProductBudget us := by
        have h := projectionPathWord_norm_le_of_bounds P hnP us.reverse (by
          intro v hv
          exact htailNorm v (List.mem_reverse.mp hv))
        simpa only [projectionPathProductBudget_reverse] using h
      have herrn := (hilbertSchmidtNorm_comp_left_le hm.1 _).trans
        (mul_le_mul hwordNorm hm.2 (hilbertSchmidtNorm_nonneg _)
          (projectionPathProductBudget_nonneg us))
      exact (add_le_add ((hilbertSchmidtNorm_mul_contraction_right hd hnP).trans hdn)
        herrn).trans_eq (by dsimp only [markedPathLeftBudget]; ring)

theorem markedProjectionPath_right_reduction
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η : ℝ} (M : ℕ → H →L[ℂ] H) (C : ℕ → ℝ)
    (us : List (ProjectionPathFactor H)) (k : ℕ)
    (hmerge : ∀ n, (hn : n < us.length) →
      M (k + n + 1) = match us[n] with
        | .letter u => M (k + n) * u.operator
        | .projection => M (k + n))
    (hmarked : ∀ n, n ≤ us.length →
      IsHilbertSchmidt (M (k + n) * P - P * M (k + n)) ∧
        hilbertSchmidtNorm (M (k + n) * P - P * M (k + n)) ≤
          η * C (k + n) * Real.sqrt B)
    (hn : ∀ u ∈ us, ProjectionPathNormControlled u) :
    IsHilbertSchmidt
        (M k * projectionPathWord P us -
          M (k + us.length) * projectionPathTerminal P us) ∧
      hilbertSchmidtNorm
        (M k * projectionPathWord P us -
          M (k + us.length) * projectionPathTerminal P us) ≤
        η * markedPathRightBudget C k us * Real.sqrt B := by
  induction us generalizing k with
  | nil =>
    simp only [projectionPathWord, List.length_nil, Nat.add_zero, projectionPathTerminal,
      projectionPathHasProjection, Bool.false_eq_true, ↓reduceIte, mul_one, sub_self,
      markedPathRightBudget, mul_zero, zero_mul, hilbertSchmidtNorm, hilbertSchmidtSq_zero,
      ENNReal.toReal_zero, Real.sqrt_zero]
    exact ⟨isHilbertSchmidt_zero, le_rfl⟩
  | cons u us ih =>
    have hstep := hmerge 0 (by simp only [List.length_cons]; omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hstep
    have htailMerge : ∀ n, (hn : n < us.length) →
        M (k + 1 + n + 1) = match us[n] with
          | .letter v => M (k + 1 + n) * v.operator
          | .projection => M (k + 1 + n) := by
      intro n hn
      have h := hmerge (n + 1) (by simp only [List.length_cons]; omega)
      change M (k + (n + 1) + 1) = match us[n] with
        | .letter v => M (k + (n + 1)) * v.operator
        | .projection => M (k + (n + 1)) at h
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using h
    have htailMarked : ∀ n, n ≤ us.length →
        IsHilbertSchmidt (M (k + 1 + n) * P - P * M (k + 1 + n)) ∧
          hilbertSchmidtNorm (M (k + 1 + n) * P - P * M (k + 1 + n)) ≤
            η * C (k + 1 + n) * Real.sqrt B := by
      intro n hn
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using
        hmarked (n + 1) (by simp only [List.length_cons]; omega)
    have htailNorm : ∀ v ∈ us, ProjectionPathNormControlled v :=
      fun v hv => hn v (List.mem_cons_of_mem u hv)
    obtain ⟨hd, hdn⟩ := ih (k + 1) htailMerge htailMarked htailNorm
    have hend : k + (u :: us).length = k + 1 + us.length := by
      simp only [List.length_cons]; omega
    cases u with
    | letter u =>
      constructor
      · simpa only [projectionPathWord, ← mul_assoc, ← hstep, hend,
          projectionPathTerminal_letter] using hd
      · simpa only [projectionPathWord, ← mul_assoc, ← hstep, hend,
          projectionPathTerminal_letter, markedPathRightBudget] using hdn
    | projection =>
      have hm := hmarked 0 (by simp only [List.length_cons]; omega)
      simp only [Nat.add_zero] at hm
      have hf := hmarked (ProjectionPathFactor.projection :: us).length le_rfl
      rw [hend] at hf
      have he :
          M k * projectionPathWord P (ProjectionPathFactor.projection :: us) -
            M (k + (ProjectionPathFactor.projection :: us).length) *
              projectionPathTerminal P (ProjectionPathFactor.projection :: us) =
          P * (M (k + 1) * projectionPathWord P us -
            M (k + 1 + us.length) * projectionPathTerminal P us) +
          (M k * P - P * M k) * projectionPathWord P us -
          (M (k + 1 + us.length) * P - P * M (k + 1 + us.length)) *
            projectionPathTerminal P us := by
        rw [projectionPathWord, hend, hstep]
        rw [projectionPathTerminal_projection]
        noncomm_ring
        rw [projection_mul_pathTerminal P hP us]
      have herr := hm.1.comp_right (projectionPathWord P us)
      have hfinal := hf.1.comp_right (projectionPathTerminal P us)
      refine ⟨he ▸ ((hd.comp_left P).add herr).sub hfinal, ?_⟩
      rw [he]
      apply (hilbertSchmidtNorm_sub_le ((hd.comp_left P).add herr) hfinal).trans
      apply (add_le_add (hilbertSchmidtNorm_add_le (hd.comp_left P) herr)
        (hilbertSchmidtNorm_mul_contraction_right hf.1
          (projectionPathTerminal_norm_le P hnP us))).trans
      have herrn := (hilbertSchmidtNorm_comp_right_le hm.1 _).trans
        (mul_le_mul (projectionPathWord_norm_le_of_bounds P hnP us htailNorm)
          hm.2 (hilbertSchmidtNorm_nonneg _) (projectionPathProductBudget_nonneg us))
      exact (add_le_add
        (add_le_add ((hilbertSchmidtNorm_mul_contraction_left hd hnP).trans hdn) herrn)
        hf.2).trans_eq (by dsimp only [markedPathRightBudget]; ring)

end HighDimensionalNeumannPolya
