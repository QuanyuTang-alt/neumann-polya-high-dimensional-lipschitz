module

public import HighDimensionalNeumannPolya.TrialBand
public import HighDimensionalNeumannPolya.SourceAngularCommutators

/-! The multiplier at an output row has one angular derivative loss,
and carries the row's true band support. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def physicalSlotRoot (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d) (y : Point d) :=
  primaryOutputWeight (signedSteps d) i y * physicalRootSymbol ε a t y

def slotGradient (r : ℝ) := 1 + 2*r*(primaryAngularDerivativeBound:ℝ)

theorem slotGradient_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ slotGradient r := by
  unfold slotGradient
  positivity

variable {a : ℝ} (ε : ℝ≥0) (ha : 0 < a) (t : ℝ) (i : SignedSlot d)

theorem physicalSlotRoot_value (a : ℝ) (ξ : Point d) :
    physicalSlotRoot ε a t i (physicalMomentum ξ) = slotRoot ε a t i ξ := by
  rw [physicalSlotRoot,physicalRootSymbol,physicalXSymbol_physicalMomentum]
  rfl

theorem physicalSlotRoot_band (a : ℝ) :
    PhysicalBandSupported (primaryCompleteRowBand i) (physicalSlotRoot ε a t i) := by
  intro y hy
  rw [physicalSlotRoot,primaryCompleteOutputWeight_band i y hy,zero_mul]

theorem primaryOutputWeight_control :
    SourcePolynomialControl ε t 0 (slotGradient (slotRank i))
      (primaryOutputWeight (signedSteps d) i) := by
  intro e he ξ _
  rw [pow_zero,mul_one]
  constructor
  · rw [← Real.norm_eq_abs]
    exact (primaryOutputWeight_norm_le _ _ _).trans (le_add_of_nonneg_right (by positivity))
  · rw [← Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [he,mul_one])).trans ?_
    have h := primaryOutputWeight_fderiv_le_twice_index (signedSteps d) i (physicalMomentum ξ)
    push_cast at h
    exact h.trans (le_add_of_nonneg_left zero_le_one)

include ha

theorem physicalSlotRoot_smooth : ContDiff ℝ 1 (physicalSlotRoot ε a t i) :=
  (primaryOutputWeight_contDiff _ _).mul (contDiff_physicalRootSymbol ε ha t)

theorem physicalSlotRoot_control :
    SourcePolynomialControl ε t 1
      (2 * slotGradient (slotRank i) * sourcePhysicalRootConstant ε a ha) (physicalSlotRoot ε a t i) :=
  (primaryOutputWeight_control ε t i).mul (primaryOutputWeight_contDiff _ _)
    (contDiff_physicalRootSymbol ε ha t) (slotGradient_nonneg (by positivity))
    (sourcePhysicalRootConstant_nonneg ε ha) (sourcePolynomialControl_root ε ha t)

theorem physicalSlotRoot_support : PhysicalSourceSupported ε t (physicalSlotRoot ε a t i) := by
  intro y hy
  rw [physicalSlotRoot,physicalRootSymbol_source_zero ε ha t y hy,mul_zero]

theorem physicalSlotRoot_lower :
    PhysicalLowerSupported (physicalLayerCoordinate ε t) 0 (physicalSlotRoot ε a t i) := by
  intro y hy
  have hn : 0 ≤ physicalRegularization ε y := by
    have h := regularization_nonneg ε (momentumToFrequency y)
    rwa [← physicalRegularization_physicalMomentum,physicalMomentum_momentumToFrequency] at h
  rw [physicalSlotRoot,physicalRootSymbol,FrozenTrial.cutoffRoot_zero ha,mul_zero]
  unfold physicalLayerCoordinate at hy
  linarith

end HighDimensionalNeumannPolya
