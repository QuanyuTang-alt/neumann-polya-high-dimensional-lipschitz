module

public import HighDimensionalNeumannPolya.SpatialCutoffSmoothTrial
public import HighDimensionalNeumannPolya.CutoffSquareCompletion
public import HighDimensionalNeumannPolya.TrialIndex

/-!
Actual band-limited, modulated spatial-cutoff trial maps.
Their mass and weak gradient give the corrected frozen square completion
and the Neumann count bound on every finite-volume Euclidean open set.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem spatial_multiplier_commute_modulation (m : BoundedSymbol (Point d))
    (Ω : Opens (Point d)) (r : Point d) (u : L2 Ω) :
    m.operator (volume.restrict (Ω : Set (Point d))) (modulation Ω r u) =
      modulation Ω r (m.operator (volume.restrict (Ω : Set (Point d))) u) :=
  congrArg (fun A : L2 Ω →L[ℂ] L2 Ω => A u)
    (boundedSymbol_operator_mul_comm _ m (phaseSymbol r))

def spatialCutoffModulatedTrial (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (u : FreeL2 d) (hu : HasFrequencySupport R u) (r : Point d) : Sobolev Ω :=
  spatialCutoffSmoothTrial hf hL ((contDiff_modulatedFunction hu r).of_le (by simp))
    (smooth_memLp_of_bound Ω hfinite (contDiff_modulatedFunction hu r).continuous
      (∫ ξ, ‖u ξ‖) (norm_modulatedFunction_le hu r))
    (fun i => smooth_memLp_of_bound Ω hfinite
      (continuous_coordinateDeriv ((contDiff_modulatedFunction hu r).of_le (by simp)) i)
      (inverseFourierDerivativeBound u + |r i| * ∫ ξ, ‖u ξ‖)
      (norm_coordinateDeriv_modulatedFunction_le hu r i))

theorem spatialCutoffModulatedTrial_value (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (u : FreeL2 d) (hu : HasFrequencySupport R u) (r : Point d) :
    value Ω (spatialCutoffModulatedTrial hf hL hfinite u hu r) =
      modulation Ω r ((spatialCutoffValueSymbol hf).operator
        (volume.restrict (Ω : Set (Point d))) (fourierRestriction Ω u)) := by
  rw [spatialCutoffModulatedTrial, spatialCutoffSmoothTrial_value]
  change (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
    (value Ω (modulatedTrial Ω hfinite u hu r)) = _
  rw [modulatedTrial_value_eq, spatial_multiplier_commute_modulation]

theorem spatialCutoffModulatedTrial_gradient (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (u : frequencySpace (d := d) R) (r : Point d) (i : Fin d) :
    gradient Ω (spatialCutoffModulatedTrial hf hL hfinite u.val
      (frequencySpace_hasSupport u) r) i =
      modulation Ω r (
        Complex.I • ((spatialCutoffValueSymbol hf).operator
          (volume.restrict (Ω : Set (Point d))) (coefficientRestriction Ω R (momentum R i u)) +
          (r i : ℂ) • (spatialCutoffValueSymbol hf).operator
            (volume.restrict (Ω : Set (Point d))) (coefficientRestriction Ω R u)) +
        (spatialCutoffDerivativeSymbol hf hL i).operator
          (volume.restrict (Ω : Set (Point d))) (coefficientRestriction Ω R u)) := by
  rw [spatialCutoffModulatedTrial, spatialCutoffSmoothTrial_gradient]
  change (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
      (gradient Ω (modulatedTrial Ω hfinite u.val (frequencySpace_hasSupport u) r) i) +
    (spatialCutoffDerivativeSymbol hf hL i).operator (volume.restrict (Ω : Set (Point d)))
      (value Ω (modulatedTrial Ω hfinite u.val (frequencySpace_hasSupport u) r)) = _
  rw [modulatedTrial_gradient_eq, modulatedTrial_value_eq]
  simp only [spatial_multiplier_commute_modulation, map_add,
    coordinateMultiplier_eq_momentum, map_smul, mul_smul, smul_add]
  rfl

def spatialCutoffWeightedRestriction (hf : SpatialCutoffAdmissible Ω L α f)
    (R : ℝ≥0) (k : FrequencyWeight d R) : frequencySpace (d := d) R →L[ℂ] L2 Ω :=
  ((spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))).comp
    (weightedRestriction Ω R k)

def spatialCutoffWeightedDerivative (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (R : ℝ≥0) (k : FrequencyWeight d R) (i : Fin d) :
    frequencySpace (d := d) R →L[ℂ] L2 Ω :=
  ((spatialCutoffDerivativeSymbol hf hL i).operator
    (volume.restrict (Ω : Set (Point d)))).comp (weightedRestriction Ω R k)

theorem spatialCutoffWeightedCross_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (R : ℝ≥0) (k : FrequencyWeight d R) (i : Fin d) :
    IsSelfAdjoint ((spatialCutoffWeightedRestriction hf R k).adjoint.comp
      (spatialCutoffWeightedDerivative hf hL R k i)) := by
  let A := (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
  let B := (spatialCutoffDerivativeSymbol hf hL i).operator
    (volume.restrict (Ω : Set (Point d)))
  have hA : IsSelfAdjoint A := (spatialCutoffValueSymbol hf).operator_selfAdjoint _
    (fun _ => Complex.conj_ofReal _)
  have hB : IsSelfAdjoint B := (spatialCutoffDerivativeSymbol hf hL i).operator_selfAdjoint _
    (fun _ => Complex.conj_ofReal _)
  have hcomm : A * B = B * A := boundedSymbol_operator_mul_comm _ _ _
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪(spatialCutoffWeightedRestriction hf R k).adjoint
    (spatialCutoffWeightedDerivative hf hL R k i u), v⟫_ℂ =
    ⟪u, (spatialCutoffWeightedRestriction hf R k).adjoint
      (spatialCutoffWeightedDerivative hf hL R k i v)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  change ⟪B (weightedRestriction Ω R k u), A (weightedRestriction Ω R k v)⟫_ℂ =
    ⟪A (weightedRestriction Ω R k u), B (weightedRestriction Ω R k v)⟫_ℂ
  have hs := hA.isSymmetric (weightedRestriction Ω R k u)
    (B (weightedRestriction Ω R k v))
  change ⟪A (weightedRestriction Ω R k u), B (weightedRestriction Ω R k v)⟫_ℂ =
    ⟪weightedRestriction Ω R k u, A (B (weightedRestriction Ω R k v))⟫_ℂ at hs
  rw [hs]
  have hc := congrArg (fun X : L2 Ω →L[ℂ] L2 Ω => X (weightedRestriction Ω R k v)) hcomm
  change A (B (weightedRestriction Ω R k v)) = B (A (weightedRestriction Ω R k v)) at hc
  rw [hc]
  exact hB.isSymmetric _ _

def spatialCutoffFrozenTrialLinear (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (k : FrequencyWeight d R) (r : Point d) :
    frequencySpace (d := d) R →ₗ[ℂ] Sobolev Ω where
  toFun u := spatialCutoffModulatedTrial hf hL hfinite (k.operator u).val
    (frequencySpace_hasSupport (k.operator u)) r
  map_add' u v := by
    apply value_injective Ω
    simp only [map_add, spatialCutoffModulatedTrial_value, Submodule.coe_add]
  map_smul' c u := by
    apply value_injective Ω
    simp only [map_smul, spatialCutoffModulatedTrial_value, Submodule.coe_smul, RingHom.id_apply]

theorem spatialCutoffFrozenTrial_mass (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (k : FrequencyWeight d R) (r : Point d)
    (u : frequencySpace (d := d) R) :
    (mass (spatialCutoffFrozenTrialLinear hf hL hfinite R k r u)
      (spatialCutoffFrozenTrialLinear hf hL hfinite R k r u)).re =
      ‖spatialCutoffWeightedRestriction hf R k u‖ ^ 2 := by
  change RCLike.re (inner ℂ (value Ω _) (value Ω _)) = _
  rw [inner_self_eq_norm_sq]
  change ‖value Ω (spatialCutoffModulatedTrial hf hL hfinite (k.operator u).val
    (frequencySpace_hasSupport (k.operator u)) r)‖ ^ 2 = _
  rw [spatialCutoffModulatedTrial_value, norm_modulation]
  rfl

theorem spatialCutoffFrozenTrial_energy (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (k : FrequencyWeight d R) (r : Point d)
    (u : frequencySpace (d := d) R) :
    (energy (spatialCutoffFrozenTrialLinear hf hL hfinite R k r u)
      (spatialCutoffFrozenTrialLinear hf hL hfinite R k r u)).re =
      ∑ i, ‖spatialCutoffWeightedRestriction hf R k (momentum R i u) +
        (r i : ℂ) • spatialCutoffWeightedRestriction hf R k u -
        Complex.I • spatialCutoffWeightedDerivative hf hL R k i u‖ ^ 2 := by
  change RCLike.re (inner ℂ (gradient Ω _) (gradient Ω _)) = _
  rw [inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖gradient Ω (spatialCutoffModulatedTrial hf hL hfinite (k.operator u).val
    (frequencySpace_hasSupport (k.operator u)) r) i‖ ^ 2 = _
  rw [spatialCutoffModulatedTrial_gradient, norm_modulation]
  have hc : momentum R i (k.operator u) = k.operator (momentum R i u) :=
    (congrArg (fun X : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R =>
      X u) (k.operator_commute_momentum i).eq).symm
  rw [hc]
  change ‖Complex.I • (spatialCutoffWeightedRestriction hf R k (momentum R i u) +
    (r i : ℂ) • spatialCutoffWeightedRestriction hf R k u) +
    spatialCutoffWeightedDerivative hf hL R k i u‖ ^ 2 = _
  have he (a b : L2 Ω) : Complex.I • a + b = Complex.I • (a - Complex.I • b) := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  rw [he, norm_smul, Complex.norm_I, one_mul]

def spatialCutoffFrozenNumerator (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (R : ℝ≥0) (k g : FrequencyWeight d R) (p t : ℝ) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  FrozenTrial.numerator (spatialCutoffWeightedRestriction hf R k) (momentum R) g.operator p t +
    (2 : ℂ) • FrozenTrial.cutoffGradientCorrection
      (spatialCutoffWeightedRestriction hf R k)
      (spatialCutoffWeightedDerivative hf hL R k) (momentum R)

theorem spatialCutoffFrozenNumerator_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (R : ℝ≥0) (k g : FrequencyWeight d R) (p t : ℝ) :
    IsSelfAdjoint (spatialCutoffFrozenNumerator hf hL R k g p t) :=
  (FrozenTrial.numerator_selfAdjoint _ _ _ g.operator_selfAdjoint p t).add
    ((show IsSelfAdjoint (2 : ℂ) by simp).smul
      (FrozenTrial.cutoffGradientCorrection_selfAdjoint _ _ _ (momentum_selfAdjoint R)
        (spatialCutoffWeightedCross_selfAdjoint hf hL R k)))

theorem spatialCutoffFrozen_square_completion (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (k g : FrequencyWeight d R) (p t : ℝ) (r : Point d)
    (u : frequencySpace (d := d) R) :
    (⟪u, (spatialCutoffFrozenNumerator hf hL R k g p t -
      frozenDenominator R g t r * frozenDenominator R g t r) u⟫_ℂ).re =
      2 * positiveForm p (spatialCutoffFrozenTrialLinear hf hL hfinite R k r u) -
        ‖FrozenTrial.gram (spatialCutoffWeightedRestriction hf R k) u -
          frozenDenominator R g t r u‖ ^ 2 := by
  rw [positiveForm, spatialCutoffFrozenTrial_mass, spatialCutoffFrozenTrial_energy]
  exact FrozenTrial.cutoff_square_completion _ _ _ (momentum_selfAdjoint R)
    (spatialCutoffWeightedCross_selfAdjoint hf hL R k) _
    g.operator_selfAdjoint p t (fun i => r i) u

theorem spatialCutoffFrozen_index_le_count (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (k g mc : FrequencyWeight d R) (p t l : ℝ)
    (hp : 0 < p) (hl : 0 ≤ l) (hmc : ∀ ξ, 0 ≤ mc.symbol ξ) (r : Point d) :
    operatorPositiveIndex (spatialCutoffFrozenNumerator hf hL R k g p t -
      frozenDenominator R g t r * frozenDenominator R g t r - (l : ℂ) • mc.operator) ≤
        count Ω p := by
  rw [count_eq_formIndex Ω hp]
  apply operatorIndex_le_formIndex_of_domination Ω p _
    (spatialCutoffFrozenTrialLinear hf hL hfinite R k r)
  intro u
  have hs := spatialCutoffFrozen_square_completion hf hL hfinite R k g p t r u
  have hp0 := mul_nonneg hl (mc.operator_nonnegative hmc u)
  have hn := sq_nonneg ‖FrozenTrial.gram (spatialCutoffWeightedRestriction hf R k) u -
    frozenDenominator R g t r u‖
  rw [sub_apply, inner_sub_right, Complex.sub_re, hs, smul_apply, inner_smul_right]
  change _ - ((l : ℂ) * ⟪u, mc.operator u⟫_ℂ).re ≤ _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [hp0, hn]

end HighDimensionalNeumannPolya
