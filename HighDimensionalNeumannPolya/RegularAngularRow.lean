module

public import HighDimensionalNeumannPolya.AngularCountRow
public import HighDimensionalNeumannPolya.SignedSlotSum

/-! Quantitative angular data shared by all the rows to be
estimated. The constant input is deliberately excluded. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def slotDirection (i : SignedSlot d) : RowDirection d := primaryRowLabel (signedSteps d) i

theorem slotDirection_rank (i : SignedSlot d) :
    slotRank i = (slotDirection i).degree + 1 := by
  unfold slotDirection
  cases h : primaryRowLabel (signedSteps d) i with
  | none =>
    rw [(primaryRowLabel_none_iff _ _).mp h]
    exact primaryCompleteSplitting_central_index d
  | some k => exact primaryCompleteRowIndex_eq_coordinate i k h

namespace AngularCountRow

def directional (D : AngularCountRow d) (q : RowDirection d) : Prop :=
  match q with
  | some k => ∀ y, D.b y ≠ 0 → 1 / 25 ≤ primaryAngularSign k.2 * y k.1
  | none => ∀ y, D.b y ≠ 0 → ∀ i, |y i| ≤ 1 / 5

structure Regular (D : AngularCountRow d) (q : RowDirection d) : Prop where
  card : D.s.card ≤ 2 * (q.degree+1) + 1
  deriv : ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
    B + G = primaryOutputDerivativeBudget (q.degree+1) + primaryEntryDerivativeBudget (q.degree+1) ∧
    (∀ y, ‖fderiv ℝ D.b y‖ ≤ B) ∧ (∀ i y, ‖fderiv ℝ (D.g i) y‖ ≤ G)
  band : ∃ u : Finset (Fin d), PhysicalBandSupported u D.b ∧ q.degree ≤ u.card
  active : D.directional q

theorem regular_output (i : SignedSlot d) : (output i).Regular (slotDirection i) := by
  have hi := slotDirection_rank i
  refine ⟨?_,?_,⟨primaryCompleteRowBand i,primaryCompleteOutputWeight_band i,?_⟩,?_⟩
  · rw [← hi]
    change (primaryRowColumns (signedSteps d).length i).card ≤ _
    rw [primaryRowColumns_card]
    exact Nat.add_le_add_right (primaryRowStage_le_twice_index _ _) 1
  · rw [← hi]
    exact ⟨primaryOutputDerivativeBudget (slotRank i),primaryEntryDerivativeBudget (slotRank i),
      by unfold primaryOutputDerivativeBudget; positivity,
      by unfold primaryEntryDerivativeBudget; positivity,rfl,
      primaryOutputWeight_fderiv_le_twice_index _ i,
      primarySplittingMatrix_row_fderiv_le_twice_index _ i⟩
  · have h : (primaryCompleteRowBand i).card + 1 = slotRank i :=
      primaryCompleteRowBand_card_index i
    omega
  cases h : slotDirection i with
  | some k => exact primaryCompleteOutputWeight_ordinary_support i k h
  | none => exact primaryCompleteOutputWeight_central_support i h

theorem entry_budget (n : ℕ) :
    (primaryAngularDerivativeBound:ℝ) ≤ primaryEntryDerivativeBudget (n+1) := by
  have ht := FrozenTrial.transitionDerivativeBound_pos
  have h : (primaryAngularDerivativeBound:ℝ) ≤ 2 * (primaryRotationDerivativeBound:ℝ) := by
    change 48 * FrozenTrial.transitionDerivativeBound ≤
      2 * (12 * Real.pi * FrozenTrial.transitionDerivativeBound)
    linarith only [mul_le_mul_of_nonneg_right Real.two_le_pi ht.le]
  exact h.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) n)])
    primaryRotationDerivativeBound.coe_nonneg)

theorem regular_input (i : SignedSlot d) (k : PrimaryAngularStep d) (hk : slotDirection i = some k) :
    (input i).Regular (some k) := by
  let qs := signedSteps d
  have hq : primaryRowLabel qs i = some k := hk
  have hi : slotRank i = k.1.val + 1 := primaryCompleteRowIndex_eq_coordinate _ _ hk
  have he (y : Point d) : (input i).b y = (output i).b y *
      primaryAngularFall (signedPrimaryCoordinate k y) := by
    change incomingWeight qs i y = primaryOutputWeight qs i y * _
    rw [incoming_ordinary qs i hq,primaryOutputWeight_ordinary qs i k hq]
    rfl
  refine ⟨?_,?_,⟨primaryCompleteRowBand i,?_,?_⟩,?_⟩
  · simp [input]
  · refine ⟨primaryOutputDerivativeBudget (k.1.val+1) + primaryEntryDerivativeBudget (k.1.val+1),
      0,by unfold primaryOutputDerivativeBudget primaryEntryDerivativeBudget; positivity,le_rfl,
      add_zero _,?_,by simp [input]⟩
    intro y
    change ‖fderiv ℝ (incomingWeight qs i) y‖ ≤ _
    rw [incoming_ordinary qs i hq,← hi]
    apply (primaryAuxiliaryWeight_fderiv_le _ _ y).trans
    rw [primaryRowPrefix_length,show (primaryRowPosition qs.length i : ℝ)+2 =
      ((primaryRowPosition qs.length i:ℝ)+1) + 1 by ring,add_mul,one_mul]
    apply add_le_add _ (hi.symm ▸ entry_budget k.1.val)
    apply mul_le_mul_of_nonneg_right _ primaryAngularDerivativeBound.coe_nonneg
    exact_mod_cast (show primaryRowPosition qs.length i + 1 ≤ 2 * primaryRowIndex qs.length i by
      unfold primaryRowIndex; omega)
  · intro y hy
    rw [he,show (output i).b y = 0 from primaryCompleteOutputWeight_band i y hy,zero_mul]
  · have h : (primaryCompleteRowBand i).card + 1 = slotRank i :=
      primaryCompleteRowBand_card_index i
    change k.1.val ≤ _
    omega
  intro y hy
  rw [he] at hy
  exact primaryCompleteOutputWeight_ordinary_support i k hq y (left_ne_zero_of_mul hy)

end AngularCountRow
end HighDimensionalNeumannPolya
