module

public import HighDimensionalNeumannPolya.MarkedProjectionPathProducts

/-!
Two-sided open paths, with a selected multiplier in the middle. The
left path is listed from the selected multiplier outwards. Once its
letters have been absorbed, any surviving projection is inserted at
the start of the right path. The same commutator gain is retained on
both sides.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def selectedPathContinuation (before after : List (ProjectionPathFactor H)) :
    List (ProjectionPathFactor H) :=
  if projectionPathHasProjection before then .projection :: after else after

theorem selectedPathContinuation_word (P : H →L[ℂ] H)
    (before after : List (ProjectionPathFactor H)) :
    projectionPathWord P (selectedPathContinuation before after) =
      projectionPathTerminal P before * projectionPathWord P after := by
  cases hp : projectionPathHasProjection before <;>
    simp only [selectedPathContinuation, projectionPathTerminal, hp, Bool.false_eq_true,
      ↓reduceIte, projectionPathWord, one_mul]

theorem selectedPathContinuation_freeProduct
    (before after : List (ProjectionPathFactor H)) :
    projectionPathFreeProduct (selectedPathContinuation before after) =
      projectionPathFreeProduct after := by
  cases hp : projectionPathHasProjection before <;>
    simp only [selectedPathContinuation, hp, Bool.false_eq_true, ↓reduceIte,
      projectionPathFreeProduct]

theorem selectedPathContinuation_terminal (P : H →L[ℂ] H)
    (before after : List (ProjectionPathFactor H))
    (hp : projectionPathHasProjection before = true ∨
      projectionPathHasProjection after = true) :
    projectionPathTerminal P (selectedPathContinuation before after) = P := by
  rcases hp with hp | hp
  · simp only [selectedPathContinuation, hp, ↓reduceIte,
      projectionPathTerminal_projection]
  · cases hb : projectionPathHasProjection before with
    | false =>
      simp only [selectedPathContinuation, hb, Bool.false_eq_true, ↓reduceIte,
        projectionPathTerminal, hp]
    | true =>
      simp only [selectedPathContinuation, hb, ↓reduceIte,
        projectionPathTerminal_projection]

def selectedMiddlePathBudget (Cleft Cright : ℕ → ℝ)
    (before after : List (ProjectionPathFactor H)) : ℝ :=
  projectionPathProductBudget after * markedPathLeftBudget Cleft 0 before +
    markedPathRightBudget Cright 0 (selectedPathContinuation before after)

theorem selectedMiddlePathBudget_nonneg (Cleft Cright : ℕ → ℝ)
    (hleft : ∀ n, 0 ≤ Cleft n) (hright : ∀ n, 0 ≤ Cright n)
    (before after : List (ProjectionPathFactor H)) :
    0 ≤ selectedMiddlePathBudget Cleft Cright before after :=
  add_nonneg
    (mul_nonneg (projectionPathProductBudget_nonneg _)
      (markedPathLeftBudget_nonneg _ hleft _ _))
    (markedPathRightBudget_nonneg _ hright _ _)

variable [CompleteSpace H]

theorem selectedMiddleProjectionPath_reduction
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1) {B η : ℝ}
    (Mleft Mright : ℕ → H →L[ℂ] H) (Cleft Cright : ℕ → ℝ)
    (before after : List (ProjectionPathFactor H))
    (hleftMerge : ∀ n, (hn : n < before.length) →
      Mleft (n + 1) = match before[n] with
        | .letter u => u.operator * Mleft n
        | .projection => Mleft n)
    (hleftMarked : ∀ n, n ≤ before.length →
      IsHilbertSchmidt (Mleft n * P - P * Mleft n) ∧
        hilbertSchmidtNorm (Mleft n * P - P * Mleft n) ≤
          η * Cleft n * Real.sqrt B)
    (hrightMerge : ∀ n, (hn : n < (selectedPathContinuation before after).length) →
      Mright (n + 1) = match (selectedPathContinuation before after)[n] with
        | .letter u => Mright n * u.operator
        | .projection => Mright n)
    (hrightMarked : ∀ n, n ≤ (selectedPathContinuation before after).length →
      IsHilbertSchmidt (Mright n * P - P * Mright n) ∧
        hilbertSchmidtNorm (Mright n * P - P * Mright n) ≤
          η * Cright n * Real.sqrt B)
    (hstart : Mright 0 = Mleft before.length)
    (hnleft : ∀ u ∈ before, ProjectionPathNormControlled u)
    (hnright : ∀ u ∈ after, ProjectionPathNormControlled u) :
    let R := selectedPathContinuation before after
    IsHilbertSchmidt
        (projectionPathWord P before.reverse * Mleft 0 * projectionPathWord P after -
          (projectionPathFreeProduct before.reverse * Mleft 0 *
            projectionPathFreeProduct after) * projectionPathTerminal P R) ∧
      hilbertSchmidtNorm
        (projectionPathWord P before.reverse * Mleft 0 * projectionPathWord P after -
          (projectionPathFreeProduct before.reverse * Mleft 0 *
            projectionPathFreeProduct after) * projectionPathTerminal P R) ≤
        η * selectedMiddlePathBudget Cleft Cright before after * Real.sqrt B := by
  dsimp only
  have hl := markedProjectionPath_left_reduction P hP hnP Mleft Cleft before 0
    (by
      intro n hn
      simp only [Nat.zero_add]
      exact hleftMerge n hn)
    (by simpa only [Nat.zero_add] using hleftMarked) hnleft
  simp only [Nat.zero_add] at hl
  have hnR : ∀ u ∈ selectedPathContinuation before after, ProjectionPathNormControlled u := by
    intro u hu
    cases hb : projectionPathHasProjection before with
    | false =>
      simp only [selectedPathContinuation, hb, Bool.false_eq_true, ↓reduceIte] at hu
      exact hnright u hu
    | true =>
      simp only [selectedPathContinuation, hb, ↓reduceIte, List.mem_cons] at hu
      rcases hu with rfl | hu
      · trivial
      · exact hnright u hu
  have hr := markedProjectionPath_right_reduction P hP hnP Mright Cright
    (selectedPathContinuation before after) 0
    (by
      intro n hn
      simp only [Nat.zero_add]
      exact hrightMerge n hn)
    (by simpa only [Nat.zero_add] using hrightMarked) hnR
  simp only [Nat.zero_add] at hr
  have hlf := markedProjectionPath_left_freeProduct Mleft before 0 (by
    intro n hn
    simp only [Nat.zero_add]
    exact hleftMerge n hn)
  have hrf := markedProjectionPath_right_freeProduct Mright
    (selectedPathContinuation before after) 0 (by
      intro n hn
      simp only [Nat.zero_add]
      exact hrightMerge n hn)
  simp only [Nat.zero_add] at hlf hrf
  rw [selectedPathContinuation_freeProduct, hstart, ← hlf] at hrf
  rw [← hrf] at hr
  have he :
      projectionPathWord P before.reverse * Mleft 0 * projectionPathWord P after -
        (projectionPathFreeProduct before.reverse * Mleft 0 * projectionPathFreeProduct after) *
          projectionPathTerminal P (selectedPathContinuation before after) =
      (projectionPathWord P before.reverse * Mleft 0 -
        Mleft before.length * projectionPathTerminal P before) * projectionPathWord P after +
      (Mright 0 * projectionPathWord P (selectedPathContinuation before after) -
        (projectionPathFreeProduct before.reverse * Mleft 0 * projectionPathFreeProduct after) *
          projectionPathTerminal P (selectedPathContinuation before after)) := by
    rw [selectedPathContinuation_word, hstart]
    noncomm_ring
  refine ⟨he ▸ (hl.1.comp_right _).add hr.1, ?_⟩
  rw [he]
  apply (hilbertSchmidtNorm_add_le (hl.1.comp_right _) hr.1).trans
  have hln := (hilbertSchmidtNorm_comp_right_le hl.1 _).trans
    (mul_le_mul (projectionPathWord_norm_le_of_bounds P hnP after hnright) hl.2
      (hilbertSchmidtNorm_nonneg _) (projectionPathProductBudget_nonneg after))
  exact (add_le_add hln hr.2).trans_eq (by dsimp only [selectedMiddlePathBudget]; ring)

end HighDimensionalNeumannPolya
