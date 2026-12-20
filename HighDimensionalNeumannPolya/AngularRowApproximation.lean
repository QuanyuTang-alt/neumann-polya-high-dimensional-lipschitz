module

public import HighDimensionalNeumannPolya.AngularCountRow
public import HighDimensionalNeumannPolya.GridCountLimit
public import HighDimensionalNeumannPolya.TrialGridLimit

/-! All inputs and outputs converge on one sequence of grids. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
namespace Quadrature
variable (Q : Quadrature A) (M : Q.space →L[ℂ] Q.space) (i : SignedSlot d)

def inputRow := gridInputTrial Q.basis Q.raw.y (signedSteps d)
  (inputShift (signedSteps d).length i) M
def outputRow := gridDiagonalTrial Q.basis Q.raw.y (signedSteps d) M i

end Quadrature

namespace RowApproximation
variable {M : GridSequence R} {T : FreeL2 d →L[ℂ] FreeL2 d}
  (h : RowApproximation R M T) (hf : Fine R) (i : SignedSlot d)

include h hf

theorem input :
    RowApproximation R (fun n => (R n).inputRow (M n) i) ((AngularCountRow.input i).op T) := by
  let D := AngularCountRow.input i
  have hs : GridSymbol R (fun n k => primaryInputVector (signedSteps d) ((R n).raw.y k) 1
      (inputShift (signedSteps d).length i)) D.weight := by
    refine ⟨hf,D.weight_continuous.continuousOn,fun n k => ?_⟩
    rw [incoming_eq,one_mul]
    rfl
  rw [AngularCountRow.op,AngularCountRow.input_core]
  exact h.sandwich hs D.weight_self

set_option maxHeartbeats 500000 in
theorem output :
    RowApproximation R (fun n => (R n).outputRow (M n) i) ((AngularCountRow.output i).op T) := by
  let D := AngularCountRow.output i
  have hs : GridSymbol R (fun n => primaryOutputWeight (signedSteps d) i ∘ (R n).raw.y)
      D.weight := ⟨hf,D.weight_continuous.continuousOn,fun _ _ => rfl⟩
  have hg (j : SignedSlot d) : GridSymbol R (fun n => gridRotationEntry (R n).raw.y
      (signedSteps d) i j) (D.column j) :=
    ⟨hf,(D.column_continuous j).continuousOn,fun _ _ => rfl⟩
  rw [AngularCountRow.output_op]
  exact RowApproximation.sum (fun j =>
    (h.sandwich hs D.weight_self).sandwich (hg j) (D.column_self j))

end RowApproximation

theorem Fine.approximation {R : ℕ → Quadrature (trialBand (d:=d) ε t)} (h : Fine R)
    (C : GridSource d) {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    RowApproximation R (fun n => ((R n).grid C).trial C ε a t)
      (originalCutoffNumerator C.cut C.nonneg ε ha ht) :=
  ⟨fun _ => GridBand.trial_self _ _ _ _ _,originalCutoffNumerator_selfAdjoint _ _ _ _ _,
    originalCutoffNumerator_isTraceClass _ _ C.fin _ _ _,h.trial C ha ht⟩

end HighDimensionalNeumannPolya
