module

public import HighDimensionalNeumannPolya.PrimaryIncoming
public import HighDimensionalNeumannPolya.PrimaryDiagonalCountInputs
public import HighDimensionalNeumannPolya.GridTrialSupport

/-! Unified row data for both the primary outputs and the inputs.
Only the central input lacks a signed localization. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

structure AngularCountRow (d : ℕ) where
  b : Point d → ℝ
  smooth : ContDiff ℝ 1 b
  bound : ∀ x, |b x| ≤ 1
  s : Finset (SignedSlot d)
  g : SignedSlot d → Point d → ℝ
  gs : ∀ i, ContDiff ℝ 1 (g i)
  gb : ∀ i x, |g i x| ≤ 1
  partition : ∀ x, ∑ i ∈ s, g i x * g i x = 1

namespace AngularCountRow
variable (D : AngularCountRow d) (T : FreeL2 d →L[ℂ] FreeL2 d)

def weight := angularBoundedSymbol D.b D.smooth D.bound
def column (i : SignedSlot d) := angularBoundedSymbol (D.g i) (D.gs i) (D.gb i)
def core := finiteDiagonalConjugation D.s (fun i => (D.column i).operator volume) T
def op := D.weight.operator volume * D.core T * D.weight.operator volume

theorem weight_self : IsSelfAdjoint (D.weight.operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ _ fun _ => Complex.conj_ofReal _

theorem column_self (i : SignedSlot d) : IsSelfAdjoint ((D.column i).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ _ fun _ => Complex.conj_ofReal _

theorem weight_continuous : Continuous D.weight.symbol :=
  Complex.continuous_ofReal.comp
    (D.smooth.continuous.comp (by unfold physicalMomentum; fun_prop))

theorem column_continuous (i : SignedSlot d) : Continuous (D.column i).symbol :=
  Complex.continuous_ofReal.comp
    ((D.gs i).continuous.comp (by unfold physicalMomentum; fun_prop))

variable (i : SignedSlot d)

def output : AngularCountRow d where
  b := primaryOutputWeight (signedSteps d) i
  smooth := primaryOutputWeight_contDiff _ _
  bound := primaryOutputWeight_abs_le _ _
  s := primaryRowColumns (signedSteps d).length i
  g j y := primarySplittingMatrix (signedSteps d) y i j
  gs _ := primarySplittingMatrix_entry_contDiff _ _ _
  gb _ := primarySplittingMatrix_entry_abs_le _ _ _
  partition := primarySplittingMatrix_columns_sq_sum _ _

def input : AngularCountRow d where
  b := incomingWeight (signedSteps d) i
  smooth := by
    unfold incomingWeight
    split
    · exact contDiff_const
    exact primaryAuxiliaryWeight_contDiff _ _
  bound := by
    intro y
    unfold incomingWeight
    cases primaryRowLabel (signedSteps d) i
    · simp
    rw [← Real.norm_eq_abs]
    exact primaryAuxiliaryWeight_norm_le _ _ _
  s := {i}
  g _ _ := 1
  gs _ := contDiff_const
  gb _ _ := by simp
  partition := by simp

theorem input_core : (input i).core T = T := by
  have e : ((input i).column i).operator volume = 1 := by
    refine (BoundedSymbol.operator_eq_of_symbol_eq _ volume unitSymbol (fun _ => ?_)).trans
      unitSymbol_operator
    exact Complex.ofReal_one
  change (∑ n ∈ ({i} : Finset (SignedSlot d)), ((input i).column n).operator volume * T *
    ((input i).column n).operator volume) = _
  rw [Finset.sum_singleton,e,one_mul,mul_one]

theorem input_central :
    (input (primaryCentralSlot (signedSteps d).length)).op T = T := by
  let j := primaryCentralSlot (signedSteps d).length
  have e : (input j).weight.operator volume = 1 := by
    refine (BoundedSymbol.operator_eq_of_symbol_eq _ volume unitSymbol (fun x => ?_)).trans
      unitSymbol_operator
    change (incomingWeight (signedSteps d) (primaryCentralSlot _) (physicalMomentum x) : ℂ) = 1
    rw [incoming_central,Complex.ofReal_one]
  rw [op,input_core,e,one_mul,mul_one]

theorem output_op : (output i).op T =
    let U := (primaryOutputWeightSymbol (signedSteps d) i).operator volume
    ∑ n, (primaryEntrySymbol (signedSteps d) i n).operator volume *
      (U*T*U) * (primaryEntrySymbol (signedSteps d) i n).operator volume := by
  rw [op,core,finiteDiagonalConjugation_sandwich _ _ _ _ (fun j _ =>
    boundedSymbol_operator_mul_comm volume _ _)]
  dsimp only [finiteDiagonalConjugation]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro n _ hn
  have h : ((output i).column n).operator volume = 0 := primaryEntrySymbol_zero_off_columns _ _ _ hn
  rw [h,zero_mul,zero_mul]

end AngularCountRow
end HighDimensionalNeumannPolya
