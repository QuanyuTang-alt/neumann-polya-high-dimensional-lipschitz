module

public import HighDimensionalNeumannPolya.OriginalCutoffCompression
public import HighDimensionalNeumannPolya.SpatialCutoffDenominatorNormalization

/-!
Zero-extension reconstruction of the original spatial-cutoff numerator.
The actual whole-space normalized trial, and the numerator with its
scalar shift, are bounded by the genuine Neumann count.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frequencyLift_smul (R : ℝ≥0) (c : ℂ)
    (A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    frequencyLift R (c • A) = c • frequencyLift R A := by
  simp only [frequencyLift, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

theorem threeWeightNumerator_eq_frequencyLift (R : ℝ≥0)
    (P A : FreeL2 d →L[ℂ] FreeL2 d) (u v h : BoundedSymbol (Point d))
    (hu : ∀ ξ, (R : ℝ) < ‖ξ‖ → u.symbol ξ = 0)
    (hv : ∀ ξ, (R : ℝ) < ‖ξ‖ → v.symbol ξ = 0)
    (hA : A = frequencyLift R (frequencyCompression R A)) :
    threeWeightNumerator P (u.operator volume) (v.operator volume) (h.operator volume) A =
      frequencyLift R (frequencyCompression R
        (threeWeightNumerator P (u.operator volume) (v.operator volume) (h.operator volume) A)) := by
  have h₁ := supported_sandwich_eq_frequencyLift R v u hv hu P
  have h₂ := supported_sandwich_eq_frequencyLift R u v hu hv P
  have h₃ := supported_sandwich_eq_frequencyLift R u u hu hu (P * h.operator volume * P)
  have he :
      u.operator volume * P * h.operator volume * P * u.operator volume =
        u.operator volume * (P * h.operator volume * P) * u.operator volume := by
    simp only [mul_assoc]
  have hquartic := (he.trans h₃).trans
    (congrArg (fun B : FreeL2 d →L[ℂ] FreeL2 d =>
      frequencyLift R (frequencyCompression R B)) he.symm)
  change _ + _ - _ + A = frequencyLift R (frequencyCompression R (_ + _ - _ + A))
  rw [frequencyReconstruction_fourTerms]
  exact congrArg₂ (fun B C : FreeL2 d →L[ℂ] FreeL2 d => B + C)
    (congrArg₂ (fun B C : FreeL2 d →L[ℂ] FreeL2 d => B - C)
      (congrArg₂ (fun B C : FreeL2 d →L[ℂ] FreeL2 d => B + C) h₁ h₂) hquartic) hA

theorem multiplier_sandwich_frequencyLift (R : ℝ≥0) (l r : BoundedSymbol (Point d))
    (A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    l.operator volume * frequencyLift R A * r.operator volume =
      frequencyLift R (coefficientSymbolMultiplier R l * A * coefficientSymbolMultiplier R r) := by
  simp only [frequencyLift, ContinuousLinearMap.mul_def]
  rw [← ContinuousLinearMap.comp_assoc, multiplier_comp_coefficientInclusion]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [frequencyProjection_comp_multiplier]

variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem originalCutoffNumerator_eq_frequencyLift_compression
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    originalCutoffNumerator hf hL ε ha ht =
      frequencyLift R (frequencyCompression R (originalCutoffNumerator hf hL ε ha ht)) := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  have hk := originalSignedProductSymbol_frequency_supported (d := d) ε ha ht 0 0
  have hx := originalSignedProductSymbol_frequency_supported (d := d) ε ha ht 1 0
  have hD := supported_sandwich_eq_frequencyLift R _ _ hk hk
    (momentumDoubleCommutator (supportedMomentumShellTime (d := d) ε t)
      (spatialCutoffPositionOperator hf))
  have hJ := supported_sandwich_eq_frequencyLift R _ _ hk hk
    (spatialCutoffGradientOperator hf hL (supportedMomentumShellTime (d := d) ε t))
  change originalCutoffDisplacement hf ε ha ht =
    frequencyLift R (frequencyCompression R (originalCutoffDisplacement hf ε ha ht)) at hD
  change originalCutoffGradientSandwich hf hL ε ha ht =
    frequencyLift R (frequencyCompression R (originalCutoffGradientSandwich hf hL ε ha ht)) at hJ
  have hA : originalCutoffDisplacement hf ε ha ht +
      (2 : ℂ) • originalCutoffGradientSandwich hf hL ε ha ht =
        frequencyLift R (frequencyCompression R (originalCutoffDisplacement hf ε ha ht +
          (2 : ℂ) • originalCutoffGradientSandwich hf hL ε ha ht)) := by
    rw [frequencyCompression_add, frequencyCompression_smul, frequencyLift_add, frequencyLift_smul]
    exact congrArg₂ (fun A B : FreeL2 d →L[ℂ] FreeL2 d => A + (2 : ℂ) • B) hD hJ
  exact threeWeightNumerator_eq_frequencyLift R (spatialCutoffPositionOperator hf) _ _ _ _ hk hx hA

theorem originalCutoffNumerator_eq_coefficientLift
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    originalCutoffNumerator hf hL ε ha ht =
      frequencyLift R (spatialCutoffFrozenNumerator hf hL R
        (cutoffRootWeight ε ((d : ℝ) / 2) t a R) (regularizationWeight ε R)
        ((d : ℝ) / 2) t) :=
  (originalCutoffNumerator_eq_frequencyLift_compression hf hL ε ha ht).trans
    (congrArg (frequencyLift _) (frequencyCompression_originalCutoffNumerator hf hL ε ha ht))

theorem frequencyLift_sub_one_inner_le (R : ℝ≥0)
    (A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) (u : FreeL2 d) :
    (⟪u, (frequencyLift R A - 1) u⟫_ℂ).re ≤
      (⟪frequencyProjection R u, (A - 1) (frequencyProjection R u)⟫_ℂ).re := by
  simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re]
  rw [frequencyLift_inner]
  have hf : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    change RCLike.re (inner ℂ u u) = _
    rw [inner_self_eq_norm_sq]
  have hp : (⟪frequencyProjection R u, frequencyProjection R u⟫_ℂ).re =
      ‖frequencyProjection R u‖ ^ 2 := by
    change RCLike.re (inner ℂ (frequencyProjection R u) (frequencyProjection R u)) = _
    rw [inner_self_eq_norm_sq]
  rw [hf, hp]
  exact sub_le_sub_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_frequencyProjection_apply_le R u) 2) _

theorem sourceSpatialCutoffNormalizedTrial_domination
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (p t a l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (u : frequencySpace (d := d) (frozenFrequencyRadius ε p t)) :
    let R := frozenFrequencyRadius ε p t
    let W := inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r)
    (⟪u, (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r - 1) u⟫_ℂ).re ≤
      2 * positiveForm p (spatialCutoffFrozenTrialLinear hf hL hfinite R
        (cutoffRootWeight ε p t a R) r (W u)) := by
  dsimp only
  let R := frozenFrequencyRadius ε p t
  let B := sourceDenominatorSquare ε R p t l r
  let W := inverseDenominatorSqrt B
  let Z := spatialCutoffFrozenNumerator hf hL R (cutoffRootWeight ε p t a R)
    (regularizationWeight ε R) p t
  have he : sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r - 1 = W * (Z - B) * W :=
    normalizedNumerator_sub_one Z B (sourceDenominatorSquare_strictlyPositive ε R p t l ht hl r hr)
  rw [he, selfAdjoint_congruence_inner W _ (inverseDenominatorSqrt_selfAdjoint B)]
  have hs := spatialCutoffFrozen_square_completion hf hL hfinite R (cutoffRootWeight ε p t a R)
    (regularizationWeight ε R) p t r (W u)
  have hpen := mul_nonneg hl ((centralCutoffWeight (d := d) p R).operator_nonnegative
    (fun ξ => FrozenTrial.centralCutoff_nonneg _) (W u))
  have hsq := sq_nonneg ‖FrozenTrial.gram
    (spatialCutoffWeightedRestriction hf R (cutoffRootWeight ε p t a R)) (W u) -
      frozenDenominator R (regularizationWeight ε R) t r (W u)‖
  have hsplit : Z - B = Z - frozenDenominator R (regularizationWeight ε R) t r *
      frozenDenominator R (regularizationWeight ε R) t r -
        (l : ℂ) • (centralCutoffWeight (d := d) p R).operator :=
    sub_add_eq_sub_sub Z _ _
  rw [hsplit, sub_apply, inner_sub_right, Complex.sub_re, hs,
    smul_apply, inner_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [hpen, hsq]

theorem liftedSpatialCutoffNormalizedTrial_index_le_count
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (p t a l : ℝ) (hp : 0 < p) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let R := frozenFrequencyRadius ε p t
    operatorPositiveIndex (frequencyLift R
      (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r) - 1) ≤ count Ω p := by
  let R := frozenFrequencyRadius ε p t
  let W := inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r)
  let J := ((spatialCutoffFrozenTrialLinear hf hL hfinite R
    (cutoffRootWeight ε p t a R) r).comp W.toLinearMap).comp (frequencyProjection R).toLinearMap
  rw [count_eq_formIndex Ω hp]
  apply operatorIndex_le_formIndex_of_domination Ω p _ J
  intro u
  exact (frequencyLift_sub_one_inner_le R _ u).trans
    (sourceSpatialCutoffNormalizedTrial_domination hf hL hfinite ε p t a l ht hl r hr
      (frequencyProjection R u))

end HighDimensionalNeumannPolya
