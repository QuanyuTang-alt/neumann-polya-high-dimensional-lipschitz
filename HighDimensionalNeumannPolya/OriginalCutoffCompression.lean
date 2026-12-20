module

public import HighDimensionalNeumannPolya.OriginalCutoffCoefficientAlgebra
public import HighDimensionalNeumannPolya.OriginalCutoffNumerator
public import HighDimensionalNeumannPolya.FrequencyLift

/-!
Exact compression of the manuscript's original spatial-cutoff numerator.
The supported middle weight is used in the quartic term, and the two
derivative coefficients are retained in the corrected Gram numerator.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frequencyCompression_threeWeightNumerator (R : ℝ≥0)
    (P A : FreeL2 d →L[ℂ] FreeL2 d) (u v h : BoundedSymbol (Point d))
    (hh : ∀ ξ, (R : ℝ) < ‖ξ‖ → h.symbol ξ = 0) :
    frequencyCompression R (threeWeightNumerator P
      (u.operator volume) (v.operator volume) (h.operator volume) A) =
        threeWeightNumerator (frequencyCompression R P)
          (coefficientSymbolMultiplier R u) (coefficientSymbolMultiplier R v)
          (coefficientSymbolMultiplier R h) (frequencyCompression R A) := by
  have hthird :
      u.operator volume * P * h.operator volume * P * u.operator volume =
        u.operator volume * (P * h.operator volume * P) * u.operator volume := by
    simp only [mul_assoc]
  have hc := frequencyCompression_sandwich_mul R u u (P * h.operator volume * P)
  rw [frequencyCompression_supported_middle R h hh P P] at hc
  simp only [threeWeightNumerator, frequencyCompression_add, frequencyCompression_sub,
    frequencyCompression_sandwich_mul]
  rw [hthird, hc]
  simp only [mul_assoc]

variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem frequencyCompression_spatialCutoffGradientOperator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0) (t : ℝ) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    frequencyCompression R
      (spatialCutoffGradientOperator hf hL (supportedMomentumShellTime (d := d) ε t)) =
        FrozenTrial.cutoffGradientCorrection
          (((spatialCutoffValueSymbol hf).operator
            (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R))
          (fun i => ((spatialCutoffDerivativeSymbol hf hL i).operator
            (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R))
          (momentum R) := by
  simp only [spatialCutoffGradientOperator, frequencyCompression_add,
    frequencyCompression_neg, frequencyCompression_smul, frequencyCompression_fintype_sum,
    frequencyCompression_spatialCutoffQ0Operator, frequencyCompression_commutator,
    coefficient_supportedShellMomentum, frequencyCompression_spatialCutoffQ1Operator,
    FrozenTrial.cutoffGradientCorrection, ← ContinuousLinearMap.mul_def]

theorem frequencyCompression_originalCutoffGradientSandwich
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    let k := cutoffRootWeight ε ((d : ℝ) / 2) t a R
    frequencyCompression R (originalCutoffGradientSandwich hf hL ε ha ht) =
      FrozenTrial.cutoffGradientCorrection (spatialCutoffWeightedRestriction hf R k)
        (spatialCutoffWeightedDerivative hf hL R k) (momentum R) := by
  dsimp only
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  let k := cutoffRootWeight (d := d) ε ((d : ℝ) / 2) t a R
  rw [originalCutoffGradientSandwich, frequencyCompression_sandwich_mul,
    coefficient_originalSignedRoot, frequencyCompression_spatialCutoffGradientOperator]
  have hc := FrozenTrial.cutoffGradientCorrection_composition
    (((spatialCutoffValueSymbol hf).operator
      (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R))
    (fun i => ((spatialCutoffDerivativeSymbol hf hL i).operator
      (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R))
    (momentum R) k.operator k.operator_selfAdjoint k.operator_commute_momentum
  unfold spatialCutoffWeightedDerivative
  simpa only [spatialCutoffWeightedRestriction,
    weightedRestriction, ContinuousLinearMap.comp_assoc] using hc.symm

theorem frequencyCompression_originalCutoffDisplacement
    (hf : SpatialCutoffAdmissible Ω L α f) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    let k := cutoffRootWeight ε ((d : ℝ) / 2) t a R
    frequencyCompression R (originalCutoffDisplacement hf ε ha ht) =
      k.operator * FrozenTrial.doubleCommutator
        (FrozenTrial.gram (((spatialCutoffValueSymbol hf).operator
          (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)))
        (momentum R) * k.operator := by
  dsimp only
  rw [originalCutoffDisplacement, frequencyCompression_sandwich_mul,
    coefficient_originalSignedRoot, frequencyCompression_supportedMomentumDoubleCommutator,
    frequencyCompression_spatialCutoffPositionOperator]

theorem frequencyCompression_originalCutoffNumerator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    frequencyCompression R (originalCutoffNumerator hf hL ε ha ht) =
      spatialCutoffFrozenNumerator hf hL R
        (cutoffRootWeight ε ((d : ℝ) / 2) t a R) (regularizationWeight ε R)
        ((d : ℝ) / 2) t := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  let k := cutoffRootWeight (d := d) ε ((d : ℝ) / 2) t a R
  let F := ((spatialCutoffValueSymbol hf).operator
    (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)
  have hs := FrozenTrial.sourceNumerator_eq F k.operator (regularizationWeight ε R).operator
    (momentum R) k.operator_selfAdjoint (momentum_selfAdjoint R)
    (k.operator_commute _) k.operator_commute_momentum ((d : ℝ) / 2) t
  have hc := frequencyCompression_threeWeightNumerator R (spatialCutoffPositionOperator hf)
    (originalCutoffDisplacement hf ε ha ht + (2 : ℂ) •
      originalCutoffGradientSandwich hf hL ε ha ht)
    (originalSignedProductSymbol ε ha ht 0 0) (originalSignedProductSymbol ε ha ht 1 0)
    (originalSignedProductSymbol ε ha ht 0 1)
    (originalSignedProductSymbol_frequency_supported ε ha ht 0 1)
  change frequencyCompression R (originalCutoffNumerator hf hL ε ha ht) = _ at hc ⊢
  rw [hc, frequencyCompression_spatialCutoffPositionOperator,
    coefficient_originalSignedRoot, coefficient_originalSignedXRoot,
    coefficient_originalSignedSquare, frequencyCompression_add, frequencyCompression_smul,
    frequencyCompression_originalCutoffDisplacement,
    frequencyCompression_originalCutoffGradientSandwich]
  have he : threeWeightNumerator (FrozenTrial.gram F) k.operator
      (FrozenTrial.radialX (momentum R) (regularizationWeight ε R).operator
        ((d : ℝ) / 2) t * k.operator) (k.operator * k.operator)
      (k.operator * FrozenTrial.doubleCommutator (FrozenTrial.gram F) (momentum R) * k.operator +
        (2 : ℂ) • FrozenTrial.cutoffGradientCorrection
          (spatialCutoffWeightedRestriction hf R k) (spatialCutoffWeightedDerivative hf hL R k)
          (momentum R)) =
        FrozenTrial.sourceNumerator F k.operator (regularizationWeight ε R).operator
          (momentum R) ((d : ℝ) / 2) t +
            (2 : ℂ) • FrozenTrial.cutoffGradientCorrection
              (spatialCutoffWeightedRestriction hf R k) (spatialCutoffWeightedDerivative hf hL R k)
              (momentum R) := by
    simp only [threeWeightNumerator, FrozenTrial.sourceNumerator, mul_assoc, add_assoc]
  change _ = spatialCutoffFrozenNumerator hf hL R k (regularizationWeight ε R)
    ((d : ℝ) / 2) t
  rw [he, hs]
  simp only [spatialCutoffFrozenNumerator, spatialCutoffWeightedRestriction,
    weightedRestriction, F, ContinuousLinearMap.comp_assoc]

end HighDimensionalNeumannPolya
