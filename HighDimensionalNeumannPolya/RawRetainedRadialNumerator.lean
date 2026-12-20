module

public import HighDimensionalNeumannPolya.RadialSmallTestTrace
public import HighDimensionalNeumannPolya.RetainedCoefficientApproximation
public import HighDimensionalNeumannPolya.RetainedSpectralCutoff

/-!
The original retained radial numerator with x = s and denominator 1.
Every source has its actual regularized root and retained cutoff.
The scalar reference has two and three cutoff powers respectively.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem hasCompactSupport_retainedNumeratorProfile {a : ℝ} (ha : 0 < a)
    (R : ℝ) (z : FixedProductRetainedPowers) (hq : 0 < z.q) :
    HasCompactSupport (retainedNumeratorProfile a R z) := by
  apply (isCompact_Icc : IsCompact (Icc (0 : ℝ) (R + 1))).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal ?_ isClosed_Icc
  intro x hx
  change retainedNumeratorProfile a R z x ≠ 0 at hx
  constructor
  · by_contra hn
    have hz : FrozenTrial.cutoffRoot a x = 0 :=
      FrozenTrial.cutoffRoot_zero ha (by linarith only [ha, hn])
    exact hx (by simp only [retainedNumeratorProfile, hz, pow_succ, zero_mul, mul_zero])
  · by_contra hn
    have hz : Real.smoothTransition (x - R) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith only [hn])
    exact hx (by
      simp only [retainedNumeratorProfile, hz, sub_self, zero_pow (Nat.ne_of_gt hq), mul_zero])

def rawRetainedRadialProfile {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductRetainedPowers) (hq : 0 < z.q) : CompactRadialProfile where
  profile := retainedNumeratorProfile a R z
  smooth := contDiff_retainedNumeratorProfile ha R z
  compact := hasCompactSupport_retainedNumeratorProfile ha R z hq

def rawRetainedRootProfile {a : ℝ} (ha : 0 < a) (R : ℝ) : CompactRadialProfile :=
  rawRetainedRadialProfile ha R ⟨fixedLowXRootPowers, 1⟩ (by norm_num)

def rawRetainedXRootProfile {a : ℝ} (ha : 0 < a) (R : ℝ) : CompactRadialProfile :=
  rawRetainedRadialProfile ha R ⟨fixedLowXXRootPowers, 1⟩ (by norm_num)

def rawRetainedSquareProfile {a : ℝ} (ha : 0 < a) (R : ℝ) : CompactRadialProfile :=
  rawRetainedRadialProfile ha R ⟨fixedLowXSquarePowers, 1⟩ (by norm_num)

def radialThreeWeightSupportRadius (u w k : CompactRadialProfile) : ℝ≥0 :=
  max (max u.radius w.radius) k.radius

def radialThreeWeightNormBound (u w k : CompactRadialProfile) (τ : ℝ≥0) : ℝ :=
  (w.bound : ℝ) * u.bound + (u.bound : ℝ) * w.bound +
    (u.bound : ℝ) * k.bound * u.bound + (u.bound : ℝ) * (2 / τ) * u.bound

theorem radialThreeWeightNormBound_nonneg (u w k : CompactRadialProfile) (τ : ℝ≥0) :
    0 ≤ radialThreeWeightNormBound u w k τ := by
  unfold radialThreeWeightNormBound
  positivity

variable {d : ℕ}

theorem norm_radialThreeWeightNumerator_le (Ω : Opens (Point d)) (v : ℝ)
    (u w k : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    ‖radialThreeWeightNumerator Ω v u w k τ hτ‖ ≤ radialThreeWeightNormBound u w k τ :=
  norm_threeWeightNumerator_le (norm_positionProjection_le Ω)
    ((u.symbol v).norm_operator_le volume) ((w.symbol v).norm_operator_le volume)
    ((k.symbol v).norm_operator_le volume) (radialDampedOperator_norm_le Ω v u u hτ)

theorem radialThreeWeightClassicalValue_abs_le (v : ℝ)
    (u w k : CompactRadialProfile) (τ : ℝ≥0) (ξ : Point d) :
    |radialThreeWeightClassicalValue v u w k ξ| ≤ radialThreeWeightNormBound u w k τ := by
  have h := (radialThreeWeightReferenceSymbol v u w k).norm_le ξ
  rw [radialThreeWeightReferenceSymbol_value, Complex.norm_real, Real.norm_eq_abs] at h
  have he : ((radialThreeWeightReferenceSymbol (d := d) v u w k).bound : ℝ) =
      (w.bound : ℝ) * u.bound + (u.bound : ℝ) * w.bound + (u.bound : ℝ) * k.bound * u.bound := by
    simp only [radialThreeWeightReferenceSymbol, boundedSymbolSub, boundedSymbolAdd,
      boundedSymbolMul, NNReal.coe_add, NNReal.coe_mul, CompactRadialProfile.symbol,
      radialWeightSymbol]
  rw [he] at h
  exact h.trans (le_add_of_nonneg_right (by positivity))

def rawRetainedNumerator (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  radialThreeWeightNumerator Ω 0 (rawRetainedRootProfile ha R)
    (rawRetainedXRootProfile ha R) (rawRetainedSquareProfile ha R) τ hτ

def rawRetainedClassicalValue (a R : ℝ) (ξ : Point d) : ℝ :=
  let x := shellX d 0 ξ
  let k := FrozenTrial.cutoffRoot a x
  let ρ := 1 - Real.smoothTransition (x - R)
  2 * x * k ^ 2 * ρ ^ 2 - k ^ 4 * ρ ^ 3

theorem radialThreeWeightClassicalValue_eq_rawRetained {a : ℝ} (ha : 0 < a)
    (R : ℝ) (ξ : Point d) :
    radialThreeWeightClassicalValue 0 (rawRetainedRootProfile ha R)
      (rawRetainedXRootProfile ha R) (rawRetainedSquareProfile ha R) ξ =
        rawRetainedClassicalValue a R ξ := by
  simp only [radialThreeWeightClassicalValue, rawRetainedRootProfile,
    rawRetainedXRootProfile, rawRetainedSquareProfile, rawRetainedRadialProfile,
    retainedNumeratorProfile, fixedLowXRootPowers, fixedLowXXRootPowers,
    fixedLowXSquarePowers, rawRetainedClassicalValue, pow_zero, pow_one]
  ring

theorem rawRetainedClassicalValue_eq_untruncated (a R : ℝ) (ξ : Point d)
    (hx : shellX d 0 ξ ≤ R) :
    rawRetainedClassicalValue a R ξ = FrozenTrial.cutoffM a (shellX d 0 ξ) := by
  simp only [rawRetainedClassicalValue, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),
    sub_zero, one_pow, mul_one, FrozenTrial.cutoffM, FrozenTrial.cutoffH]
  ring

theorem uniform_zeroShiftRadial_small_relative_trace (u w k : CompactRadialProfile) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
      ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport (deriv f) →
      f 0 = 0 → deriv f 0 = 0 → ∀ η : ℝ≥0,
      (∀ x, ‖deriv f x‖ ≤ η) → smoothTraceFourierConstant f ≤ η →
      ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
        IsTraceClass (cfc (fun z : ℂ => f z.re)
          (radialThreeWeightNumerator Ω 0 u w k τ hτ)) ∧
        ‖operatorTrace (cfc (fun z : ℂ => f z.re)
            (radialThreeWeightNumerator Ω 0 u w k τ hτ)) -
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ : Point d, f (radialThreeWeightClassicalValue 0 u w k ξ)‖ ≤
          (η : ℝ) * radialSmallTestTraceConstant
            (radialThreeWeightSupportRadius u w k) u w k * relativeHeatMass Ω hfinite := by
  let T := radialThreeWeightSupportRadius u w k
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T : ℝ))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos f hf hcomp hf₀ hf' η hη hFourier τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hu : (0 : ℝ) + u.radius ≤ T := by
    rw [zero_add]
    change (u.radius : ℝ) ≤ (max (max u.radius w.radius) k.radius : ℝ≥0)
    exact_mod_cast (le_max_left u.radius w.radius).trans (le_max_left _ k.radius)
  have hw : (0 : ℝ) + w.radius ≤ T := by
    rw [zero_add]
    change (w.radius : ℝ) ≤ (max (max u.radius w.radius) k.radius : ℝ≥0)
    exact_mod_cast (le_max_right u.radius w.radius).trans (le_max_left _ k.radius)
  have hk : (0 : ℝ) + k.radius ≤ T := by
    rw [zero_add]
    change (k.radius : ℝ) ≤ (max (max u.radius w.radius) k.radius : ℝ≥0)
    exact_mod_cast le_max_right (max u.radius w.radius) k.radius
  have hp : 2 * |(T : ℝ)| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg T.coe_nonneg]
    linarith only [hD, hDd]
  exact radialThreeWeightNumerator_small_relative_trace hf hcomp hf₀ hf' η hη hFourier
    Ω hfinite hpos hd4 u w k hu hw hk T.coe_nonneg le_rfl hp τ hτ

set_option maxHeartbeats 800000 in
theorem uniform_rawRetainedNumerator_small_relative_trace {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
      ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport (deriv f) →
      f 0 = 0 → deriv f 0 = 0 → ∀ η : ℝ≥0,
      (∀ x, ‖deriv f x‖ ≤ η) → smoothTraceFourierConstant f ≤ η →
      ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
        IsTraceClass (cfc (fun z : ℂ => f z.re) (rawRetainedNumerator Ω ha R τ hτ)) ∧
        ‖operatorTrace (cfc (fun z : ℂ => f z.re) (rawRetainedNumerator Ω ha R τ hτ)) -
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ : Point d, f (rawRetainedClassicalValue a R ξ)‖ ≤
          (η : ℝ) *
            radialSmallTestTraceConstant
              (radialThreeWeightSupportRadius (rawRetainedRootProfile ha R)
                (rawRetainedXRootProfile ha R) (rawRetainedSquareProfile ha R))
              (rawRetainedRootProfile ha R) (rawRetainedXRootProfile ha R)
              (rawRetainedSquareProfile ha R) * relativeHeatMass Ω hfinite := by
  let u := rawRetainedRootProfile ha R
  let w := rawRetainedXRootProfile ha R
  let k := rawRetainedSquareProfile ha R
  let T := radialThreeWeightSupportRadius u w k
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T : ℝ))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos f hf hcomp hf₀ hf' η hη hFourier τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hu : (0 : ℝ) + u.radius ≤ T := by
    rw [zero_add]
    change (u.radius : ℝ) ≤ (max (max u.radius w.radius) k.radius : ℝ≥0)
    exact_mod_cast (le_max_left u.radius w.radius).trans (le_max_left _ k.radius)
  have hw : (0 : ℝ) + w.radius ≤ T := by
    rw [zero_add]
    change (w.radius : ℝ) ≤ (max (max u.radius w.radius) k.radius : ℝ≥0)
    exact_mod_cast (le_max_right u.radius w.radius).trans (le_max_left _ k.radius)
  have hk : (0 : ℝ) + k.radius ≤ T := by
    rw [zero_add]
    change (k.radius : ℝ) ≤ (max (max u.radius w.radius) k.radius : ℝ≥0)
    exact_mod_cast le_max_right (max u.radius w.radius) k.radius
  have hp : 2 * |(T : ℝ)| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg T.coe_nonneg]
    linarith only [hD, hDd]
  have h := radialThreeWeightNumerator_small_relative_trace hf hcomp hf₀ hf' η hη hFourier
    Ω hfinite hpos hd4 u w k hu hw hk T.coe_nonneg le_rfl hp τ hτ
  simpa only [u, w, k, rawRetainedNumerator, radialThreeWeightClassicalValue_eq_rawRetained]
    using h

end HighDimensionalNeumannPolya
