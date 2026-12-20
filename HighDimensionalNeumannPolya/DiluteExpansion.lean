module

public import HighDimensionalNeumannPolya.DiluteRadial
public import HighDimensionalNeumannPolya.DiluteDouble

/-! Decomposition used for both trace and Hilbert--Schmidt estimates. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
open FrozenTrial

theorem edge_left (d : ℕ) (hD : 0 ≤ D) :
    (mask d D).operator volume * freeDiff d = (edge d D).operator volume := by
  have h : freeDiff d * (mask d D).operator volume = (edge d D).operator volume :=
    edge_operator d hD
  have hs := congrArg (fun A : FreeL2 d →L[ℂ] FreeL2 d => A.adjoint) h
  rwa [sharp_adjoint_mul,(freeDiff_self d).adjoint_eq,(mask_self d D).adjoint_eq,(edge_self d D).adjoint_eq] at hs

variable (D)

def leftTerm := (edge d D).operator volume * spatialCutoffPositionOperator hf *
  (mask d D).operator volume

def rightTerm := (mask d D).operator volume * spatialCutoffPositionOperator hf *
  (edge d D).operator volume

set_option maxHeartbeats 850000 in
theorem expansion (hD : 0 ≤ D) :
    doubled D hf hL = (leftTerm D hf + rightTerm D hf) + squareTerm D hf +
      (gradientTerm D hf hL + gradientTerm D hf hL) := by
  have he : freeDiff d * (mask d D).operator volume = (edge d D).operator volume :=
    edge_operator d hD
  rw [doubled,trial,← add_mul,← mul_add,raw,add_add_add_comm,bandEnergy_add]
  simp only [mul_add,add_mul]
  unfold leftTerm rightTerm
  rw [← mul_assoc _ (freeDiff d),edge_left d hD,← mul_assoc _ (spatialCutoffPositionOperator hf),
    mul_assoc _ (freeDiff d),he]
  rfl

end Dilute
end HighDimensionalNeumannPolya
