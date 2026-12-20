module

public import HighDimensionalNeumannPolya.AngularCountRow
public import HighDimensionalNeumannPolya.PrimarySplittingCoordinates

/-! The equality of the two multisets yields equality after any
scalar test, without continuity or a no-atoms restriction. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

theorem primarySlotList_sum (n : ℕ) (f : PrimarySlots n → ℝ) :
    ((primarySlotList n).map f).sum = ∑ i, f i := by
  revert f
  induction n with
  | zero =>
    change ∀ f : Unit → ℝ, ([()].map f).sum = ∑ i, f i
    simp
  | succ n ih =>
    change ∀ f : Option (PrimarySlots n) → ℝ,
      ((none :: (primarySlotList n).map some).map f).sum = ∑ i, f i
    intro f
    rw [List.map_cons,List.sum_cons,List.map_map,ih,Fintype.sum_option]
    rfl

theorem primarySplittingVector_sum (qs : List (PrimaryAngularStep d)) (y : Point d)
    (f : ℝ → ℝ) :
    (∑ i, f (incomingWeight qs i y)) = ∑ i, f (primaryOutputWeight qs i y) := by
  have h := ((primarySplittingVector_perm qs y 1).map f).sum_eq
  rw [List.map_map,List.map_map,primarySlotList_sum,primarySlotList_sum] at h
  rw [← Equiv.sum_comp (inputShift qs.length)] at h
  simpa only [Function.comp_apply,incoming_eq,one_mul,primaryOutputWeight] using h

theorem AngularCountRow.sum_weights (y : Point d) (f : ℝ → ℝ) :
    (∑ i : SignedSlot d, f ((input i).b y)) = ∑ i : SignedSlot d, f ((output i).b y) :=
  primarySplittingVector_sum (signedSteps d) y f

end HighDimensionalNeumannPolya
