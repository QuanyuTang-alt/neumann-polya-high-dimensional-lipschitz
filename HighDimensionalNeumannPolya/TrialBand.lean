module

public import HighDimensionalNeumannPolya.SignedSlotSum
public import HighDimensionalNeumannPolya.GridTrialReference
public import HighDimensionalNeumannPolya.SupportedRootDerivatives
public import HighDimensionalNeumannPolya.PrimaryRowSourceEndpoints

/-! The actual compact momentum band. All sampled frequencies lie
in this set, and the trial root already vanishes off it. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def trialBand (ε : ℝ≥0) (t : ℝ) : Set (Point d) :=
  {ξ | 0 ≤ frozenXSymbol ε ((d:ℝ)/2) t ξ}

def unitWeyl (d : ℕ) := weyl d 1 ((d:ℝ)/2)

theorem unitWeyl_pos (hd : 0 < d) : 0 < unitWeyl d :=
  weyl_pos d zero_lt_one (by positivity)

theorem trialBand_support (ε : ℝ≥0) (t : ℝ) :
    trialBand (d:=d) ε t ⊆ Metric.closedBall 0 (frozenFrequencyRadius ε ((d:ℝ)/2) t) := by
  intro ξ hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => (frozenXSymbol_neg_outside ε _ _ ξ h).not_ge hξ

theorem trialBand_compact (ε : ℝ≥0) (t : ℝ) : IsCompact (trialBand (d:=d) ε t) :=
  (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le continuous_const (frozenXSymbol_continuous ε _ t)) (trialBand_support ε t)

theorem trialBand_measurable (ε : ℝ≥0) (t : ℝ) : MeasurableSet (trialBand (d:=d) ε t) :=
  (trialBand_compact ε t).measurableSet

theorem trialBand_radius {ε : ℝ≥0} {t : ℝ} (hε : (ε:ℝ) ≤ 1/1000)
    (ht : 0 ≤ t) (hd : 2*(t+2) ≤ (d:ℝ)) {ξ : Point d} (hξ : ξ ∈ trialBand ε t) :
    ‖physicalMomentum ξ‖ ≤ d := by
  have h := trialBand_support ε t hξ
  rw [Metric.mem_closedBall,dist_zero_right] at h
  rw [norm_physicalMomentum,mul_comm]
  refine ((le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp h).trans ?_
  rw [physicalSupportRadius,abs_of_nonneg (by positivity),abs_of_nonneg ht]
  linarith only [hd,hε]

theorem trialBand_intersection (ε : ℝ≥0) (t : ℝ) (v : Point d) :
    frozenSupportIntersection ε t v = trialBand ε t ∩ (fun ξ => ξ+v) ⁻¹' trialBand ε t := rfl

theorem trialBand_iff (ε : ℝ≥0) (t : ℝ) (ξ : Point d) :
    ξ ∈ trialBand ε t ↔ 0 ≤ frozenXSymbol ε ((d:ℝ)/2) t ξ := Iff.rfl

theorem trialBand_root_zero (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    {ξ : Point d} (hξ : ξ ∉ trialBand ε t) : frozenRootSymbol ε a t ξ = 0 :=
  frozenRootSymbol_zero ha ε t ξ (lt_of_not_ge hξ)

theorem trialBand_root_sq (ε : ℝ≥0) (a t : ℝ) {ξ : Point d} (hξ : ξ ∈ trialBand ε t) :
    frozenRootSymbol ε a t ξ ^ 2 ≤ frozenXSymbol ε ((d:ℝ)/2) t ξ :=
  (pow_le_pow_left₀ (frozenRootSymbol_nonneg ε a t ξ)
    (FrozenTrial.cutoffRoot_le_sqrt _ _) 2).trans_eq (Real.sq_sqrt hξ)

def slotSymbol (i : SignedSlot d) (ξ : Point d) :=
  primaryOutputWeight (signedSteps d) i (physicalMomentum ξ)
def slotRoot (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d) (ξ : Point d) :=
  slotSymbol i ξ * frozenRootSymbol ε a t ξ

theorem slotSymbol_continuous (i : SignedSlot d) : Continuous (slotSymbol i) :=
  (primaryOutputWeight_contDiff (signedSteps d) i (n:=1)).continuous.comp (show Continuous (physicalMomentum (d:=d)) by
    unfold physicalMomentum; fun_prop)

theorem trialRoot_continuous (ε : ℝ≥0) (a t : ℝ) : Continuous (frozenRootSymbol (d:=d) ε a t) :=
  (FrozenTrial.cutoffRoot_continuous _).comp (frozenXSymbol_continuous ε _ _)

theorem slotRoot_continuous (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d) :
    Continuous (slotRoot ε a t i) := (slotSymbol_continuous i).mul (trialRoot_continuous ε a t)

end HighDimensionalNeumannPolya
