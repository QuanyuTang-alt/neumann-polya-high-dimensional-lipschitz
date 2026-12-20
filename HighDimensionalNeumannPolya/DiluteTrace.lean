module

public import HighDimensionalNeumannPolya.DiluteExpansion
public import HighDimensionalNeumannPolya.DiluteDiagonal
public import HighDimensionalNeumannPolya.DiluteGradientTrace

/-! Exact trace and a lower bound for the second test. -/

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

set_option maxHeartbeats 800000 in
theorem doubled_trace (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 0 ≤ D) :
    IsTraceClass (doubled D hf hL) ∧
    (operatorTrace (doubled D hf hL)).re =
      2 * (spaceMass Ω f * freeMass d D - derivativeMass Ω f * volume.real (diluteBand d D)) := by
  have ha := spatialCutoffPosition_actualSandwich hf hfin _ _ (edge_mem d hD) (mask_mem d hD)
  have hb := spatialCutoffPosition_actualSandwich hf hfin _ _ (mask_mem d hD) (edge_mem d hD)
  have hc := spatialDensitySquareSandwich_trace_zero _ (spatialCutoffPositionSymbol_integrable hf hfin)
    0 0 _ _ (mask_mem d hD) (mask_mem d hD)
  have hg := gradient_trace hf hL hfin hD
  rw [expansion D hf hL hD,leftTerm,rightTerm,squareTerm]
  refine ⟨((ha.1.add hb.1).add hc.1).add (hg.1.add hg.1),?_⟩
  rw [operatorTrace_add ((ha.1.add hb.1).add hc.1) (hg.1.add hg.1),
    operatorTrace_add (ha.1.add hb.1) hc.1,operatorTrace_add ha.1 hb.1,
    operatorTrace_add hg.1 hg.1,ha.2,hb.2,hc.2,hg.2,position_mass,derivative_mass,mask_mass,
    edge_mass d hD]
  simp_rw [mul_comm ((mask d D).symbol _) ((edge d D).symbol _)]
  rw [edge_mass d hD]
  simp only [← Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re,Complex.zero_re,Complex.neg_re]
  ring

theorem doubled_lower (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 0 ≤ D) :
    2 * volume.real (diluteBand d D) * (D*spaceMass Ω f - derivativeMass Ω f) ≤
      (operatorTrace (doubled D hf hL)).re := by
  have hm : 0 ≤ spaceMass Ω f := integral_nonneg fun _ => sq_nonneg _
  rw [(doubled_trace hf hL hfin hD).2]
  linarith only [mul_le_mul_of_nonneg_left (freeMass_lower d hD) hm]

end Dilute
end HighDimensionalNeumannPolya
