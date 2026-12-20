module

public import HighDimensionalNeumannPolya.DiluteTrial
public import HighDimensionalNeumannPolya.SpatialDensitySquareKernel

/-! Split the kinetic term before bounding it, so that the large
energy p cancels. -/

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

set_option maxHeartbeats 900000

def freeDiff (d : ℕ) : FreeL2 d →L[ℂ] FreeL2 d := ((((d:ℝ)/2:ℝ):ℂ) • (1 : FreeL2 d →L[ℂ] FreeL2 d) - kinetic velocity)

theorem freeDiff_self (d : ℕ) : IsSelfAdjoint (freeDiff d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff',freeDiff,map_sub,map_smulₛₗ,
    Complex.conj_ofReal,ContinuousLinearMap.adjoint_one,kinetic,map_sum]
  simp only [velocity,sharp_adjoint_mul,(shellMomentumMultiplier_selfAdjoint _ _).adjoint_eq]

theorem bandEnergy_add (P : FreeL2 d →L[ℂ] FreeL2 d) :
    bandEnergy P velocity ((d:ℝ)/2) + bandEnergy P velocity ((d:ℝ)/2) =
      freeDiff d * P + P * freeDiff d + momentumDoubleCommutator (time d) P := by
  have he : momentumDoubleCommutator (time d) P =
      kinetic velocity * P + P * kinetic velocity -
        ((∑ i, velocity i * P * velocity i) + ∑ i, velocity i * P * velocity i) := by
    simp only [momentumDoubleCommutator,multiplierCommutator,← ContinuousLinearMap.mul_def,
      double_commutator_polynomial,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      kinetic,velocity,Finset.mul_sum,Finset.sum_mul]
  rw [he,freeDiff,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,bandEnergy]
  abel

variable (D)

def gradientTerm := (mask d D).operator volume * spatialCutoffGradientOperator hf hL (time d) *
  (mask d D).operator volume

def squareTerm := spatialDensitySquareSandwich (spatialCutoffPositionSymbol hf) 0 0
  (mask d D) (mask d D)

def doubled : FreeL2 d →L[ℂ] FreeL2 d := trial D hf hL + trial D hf hL

theorem doubled_self : IsSelfAdjoint (doubled D hf hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff',doubled,map_add,(trial_self D hf hL).adjoint_eq]

theorem doubled_index (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 0 ≤ D) :
    operatorPositiveIndex (doubled D hf hL) ≤ wholeSpaceCutoffIndex hf hL ((d:ℝ)/2) := by
  apply le_trans _ (trial_index D hf hL hfin hD)
  change strictFormIndex (fun u => (⟪u,doubled D hf hL u⟫_ℂ).re) ≤
    strictFormIndex (fun u => (⟪u,trial D hf hL u⟫_ℂ).re)
  apply strictFormIndex_le_of_pullback _ _ LinearMap.id (by simp)
  intro u hu
  simp only [doubled,add_apply,inner_add_right,Complex.add_re] at hu
  rw [LinearMap.id_apply]
  linarith only [hu]

end Dilute
end HighDimensionalNeumannPolya
