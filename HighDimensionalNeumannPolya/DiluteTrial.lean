module

public import HighDimensionalNeumannPolya.DiluteMultiplier
public import HighDimensionalNeumannPolya.BandKinetic

/-! The interior band restriction of the second trial form, realized
on the full Fourier space. -/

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
variable (D)

def velocity (i : Fin d) := (shellMomentumSymbol (time d) i).operator volume

def raw :=
  bandEnergy (spatialCutoffPositionOperator hf) velocity ((d:ℝ)/2) +
    spatialCutoffGradientOperator hf hL (time d)

def trial := (mask d D).operator volume * raw hf hL * (mask d D).operator volume

theorem trial_self : IsSelfAdjoint (trial D hf hL) :=
  ((bandEnergy_self (spatialCutoffOperators_selfAdjoint hf hL).1
    (shellMomentumMultiplier_selfAdjoint (time d)) ((d:ℝ)/2)).add
      (spatialCutoffGradientOperator_selfAdjoint hf hL _)).conjugate_self (mask_self _ _)

set_option maxHeartbeats 1200000 in
theorem compression :
    frequencyCompression (radius d) (trial D hf hL) =
      bandEnergy (gram (spatialCutoffWeightedRestriction hf (radius d) (weight d D)))
        (momentum (radius d)) ((d:ℝ)/2) +
      cutoffGradientCorrection (spatialCutoffWeightedRestriction hf (radius d) (weight d D))
        (spatialCutoffWeightedDerivative hf hL (radius d) (weight d D))
        (momentum (radius d)) := by
  let R := radius d
  let k := weight d D
  let F := ((spatialCutoffValueSymbol hf).operator
    (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)
  let Q := fun i => ((spatialCutoffDerivativeSymbol hf hL i).operator
    (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)
  have hg : frequencyCompression R (spatialCutoffGradientOperator hf hL (time d)) =
      cutoffGradientCorrection F Q (momentum R) :=
    frequencyCompression_spatialCutoffGradientOperator hf hL 0 0
  have hm (i : Fin d) : coefficientSymbolMultiplier R (shellMomentumSymbol (time d) i) =
      momentum R i := coefficient_supportedShellMomentum 0 0 i
  have he : frequencyCompression R
      (bandEnergy (spatialCutoffPositionOperator hf) velocity ((d:ℝ)/2)) =
      bandEnergy (gram F) (momentum R) ((d:ℝ)/2) := by
    simp only [bandEnergy,velocity,frequencyCompression_sub,frequencyCompression_smul,
      frequencyCompression_fintype_sum,frequencyCompression_sandwich_mul,hm,
      frequencyCompression_spatialCutoffPositionOperator]
    rfl
  rw [trial,frequencyCompression_sandwich_mul,mask_coefficient,raw,frequencyCompression_add,
    he,hg]
  exact bandEnergy_pull F Q (momentum R) ((d:ℝ)/2) k.operator k.operator_selfAdjoint
    k.operator_commute_momentum

theorem trial_index (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 0 ≤ D) :
    operatorPositiveIndex (trial D hf hL) ≤ wholeSpaceCutoffIndex hf hL ((d:ℝ)/2) := by
  let R := radius d
  let k := weight d D
  let J := (wholeSpaceFrozenTrialLinear R k 0).comp (frequencyProjection R).toLinearMap
  change strictFormIndex (fun u => (⟪u,trial D hf hL u⟫_ℂ).re) ≤
    strictFormIndex (wholeSpaceCutoffForm hf hL ((d:ℝ)/2))
  apply strictFormIndex_le_of_pullback _ _ J (wholeSpaceCutoffForm_zero _ _ _)
  intro u hu
  have he : trial D hf hL = frequencyLift R (frequencyCompression R (trial D hf hL)) :=
    supported_sandwich_eq_frequencyLift R _ _ (mask_ball hD) (mask_ball hD) _
  rw [he,frequencyLift_inner,compression,bandEnergy_re _ _ _ (momentum_selfAdjoint _)
    (spatialCutoffWeightedCross_selfAdjoint _ _ _ _)] at hu
  rw [wholeSpaceCutoffForm,show J u = wholeSpaceFrozenTrialLinear R k 0 (frequencyProjection R u)
    from rfl,wholeSpaceCutoffTrialLinear_frozen _ _ hfin,positiveForm,
    spatialCutoffFrozenTrial_mass,spatialCutoffFrozenTrial_energy]
  simpa only [PiLp.zero_apply, Complex.ofReal_zero, zero_smul, add_zero] using hu

end Dilute
end HighDimensionalNeumannPolya
