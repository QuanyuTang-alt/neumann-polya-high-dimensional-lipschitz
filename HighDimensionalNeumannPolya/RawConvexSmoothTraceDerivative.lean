module

public import HighDimensionalNeumannPolya.RawConvexSmoothComparison
public import HighDimensionalNeumannPolya.ConvexClassicalTraceDerivative

/-!
The actual raw relative trace is differentiable. Its spectral derivative
is justified by Hilbert--Schmidt cubic interpolation, and its classical
derivative by compact frequency support on a genuine neighborhood.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem rawConvexCoefficientOperator_affine {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductPowers) (x : ℝ) :
    rawConvexCoefficientOperator (d := d) ha R z x =
      rawConvexCoefficientOperator ha R z 0 + (x : ℂ) • rawConvexIncrementOperator ha R z := by
  simp only [rawConvexCoefficientOperator, rawConvexIncrementOperator, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_zero]
  module

theorem rawConvexDampedNumerator_is_cubic (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ B₀ B₁ B₂ B₃ : FreeL2 d →L[ℂ] FreeL2 d, ∀ x,
      rawConvexDampedNumerator Ω ha R τ hτ x = operatorCubic B₀ B₁ B₂ B₃ x := by
  let P := positionProjection Ω
  let S := dampedPositionOperator Ω τ hτ
  let w := rawConvexCoefficientOperator (d := d) ha R
  let v := rawConvexIncrementOperator (d := d) ha R
  let U := w fixedLowXRootPowers 0
  let V := w fixedLowXXRootPowers 0
  let K := w fixedLowXSquarePowers 0
  let D := v fixedLowXRootPowers
  let J := v fixedLowXXRootPowers
  let L := v fixedLowXSquarePowers
  refine ⟨threeWeightNumerator P U V K (U * S * U),
    threeWeightDampedVariation P S U V K D J L,
    threeWeightDampedQuadratic P S U V K D J L, threeWeightDampedCubic P D L, ?_⟩
  intro x
  dsimp only [rawConvexDampedNumerator]
  rw [rawConvexCoefficientOperator_affine ha R fixedLowXRootPowers x,
    rawConvexCoefficientOperator_affine ha R fixedLowXXRootPowers x,
    rawConvexCoefficientOperator_affine ha R fixedLowXSquarePowers x]
  exact threeWeightDamped_affine_cubic P S U V K D J L x

theorem hasDerivAt_rawConvexDampedNumerator_smooth_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re)
      (rawConvexDampedNumerator Ω ha R τ hτ x)))
      (operatorTrace (cfc (fun z : ℂ => deriv f z.re)
        (rawConvexDampedNumerator Ω ha R τ hτ s) *
          rawConvexNumeratorVariation Ω ha R τ hτ s)) s := by
  obtain ⟨B₀, B₁, B₂, B₃, he⟩ := rawConvexDampedNumerator_is_cubic Ω ha R τ hτ
  have hHS (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ x) := by
    rw [← he x]
    exact rawConvexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ha hR hx hx1 τ hτ
  have hSA (x : ℝ) : IsSelfAdjoint (operatorCubic B₀ B₁ B₂ B₃ x) := by
    rw [← he x]
    exact rawConvexDampedNumerator_selfAdjoint Ω ha R τ hτ x
  have hg := hasDerivAt_operatorCubic_smooth_trace hf hcomp hf₀ hf'
    (hHS 0 (by norm_num) (by norm_num))
    (hHS (1 / 3) (by norm_num) (by norm_num))
    (hHS (2 / 3) (by norm_num) (by norm_num))
    (hHS 1 (by norm_num) (by norm_num)) hSA s
  have hD := hasDerivAt_rawConvexDampedNumerator Ω ha R τ hτ s
  rw [funext he] at hD
  have hident := hD.unique (hasDerivAt_operatorCubic B₀ B₁ B₂ B₃ s)
  rw [← hident] at hg
  simpa only [← he] using hg

theorem rawConvexNumeratorVariation_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    IsHilbertSchmidt (rawConvexNumeratorVariation Ω ha R τ hτ s) := by
  obtain ⟨B₀, B₁, B₂, B₃, he⟩ := rawConvexDampedNumerator_is_cubic Ω ha R τ hτ
  have hHS (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ x) := by
    rw [← he x]
    exact rawConvexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ha hR hx hx1 τ hτ
  obtain ⟨_, h₁, h₂, h₃⟩ := operatorCubic_coefficients_isHilbertSchmidt
    (hHS 0 (by norm_num) (by norm_num))
    (hHS (1 / 3) (by norm_num) (by norm_num))
    (hHS (2 / 3) (by norm_num) (by norm_num))
    (hHS 1 (by norm_num) (by norm_num))
  have hD := hasDerivAt_rawConvexDampedNumerator Ω ha R τ hτ s
  rw [funext he] at hD
  rw [hD.unique (hasDerivAt_operatorCubic B₀ B₁ B₂ B₃ s)]
  exact (h₁.add (h₂.smul _)).add (h₃.smul _)

theorem rawConvexDampedNumerator_smooth_traceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let A' := rawConvexNumeratorVariation Ω ha R τ hτ s
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
      IsTraceClass (cfc (fun z : ℂ => deriv f z.re) A * A') := by
  have hA := rawConvexDampedNumerator_selfAdjoint Ω ha R τ hτ s
  have hHS := rawConvexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ha hR hs hs1 τ hτ
  have hHS' := rawConvexNumeratorVariation_isHilbertSchmidt Ω hfinite hpos hd ha hR τ hτ s
  exact ⟨smoothHilbertSchmidt_cfc_isTraceClass hf hcomp hf₀ hf' hA hHS,
    smoothHilbertSchmidt_derivativeProduct_isTraceClass hf hcomp hf' hA hHS hHS'⟩

theorem continuous_rawConvexClassicalValue (a R : ℝ) :
    Continuous (fun y : ℝ × Point d => rawConvexClassicalValue a R y.1 y.2) := by
  have hX : Continuous (fun y : ℝ × Point d => shellX d 0 y.2) :=
    (continuous_shellX d 0).comp continuous_snd
  have hk := (FrozenTrial.cutoffRoot_continuous a).comp hX
  have hρ : Continuous (fun y : ℝ × Point d =>
      radialCutoffInterpolation R y.1 (shellX d 0 y.2)) := by
    unfold radialCutoffInterpolation radialRetainedCutoff
    fun_prop
  exact (((continuous_const.mul hX).mul (hk.pow 2)).mul (hρ.pow 2)).sub
    ((hk.pow 4).mul (hρ.pow 3))

theorem continuous_rawConvexClassicalDerivative (a R : ℝ) :
    Continuous (fun y : ℝ × Point d => rawConvexClassicalDerivative a R y.1 y.2) := by
  have hX : Continuous (fun y : ℝ × Point d => shellX d 0 y.2) :=
    (continuous_shellX d 0).comp continuous_snd
  have hk := (FrozenTrial.cutoffRoot_continuous a).comp hX
  have hρ : Continuous (fun y : ℝ × Point d =>
      radialCutoffInterpolation R y.1 (shellX d 0 y.2)) := by
    unfold radialCutoffInterpolation radialRetainedCutoff
    fun_prop
  have hΔ : Continuous (fun y : ℝ × Point d => radialCutoffIncrement R (shellX d 0 y.2)) := by
    unfold radialCutoffIncrement radialRetainedCutoff
    fun_prop
  exact ((((continuous_const.mul hX).mul (hk.pow 2)).mul hρ).mul hΔ).sub
    ((((continuous_const.mul (hk.pow 4)).mul (hρ.pow 2)).mul hΔ))

theorem hasDerivAt_rawConvexClassical_smooth_integral {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    HasDerivAt (fun x => ∫ ξ : Point d, f (rawConvexClassicalValue a R x ξ))
      (∫ ξ : Point d, (rawConvexClassicalDerivative a R s ξ : ℂ) *
        deriv f (rawConvexClassicalValue a R s ξ)) s := by
  have hc := continuous_rawConvexClassicalValue (d := d) a R
  have hd := continuous_rawConvexClassicalDerivative (d := d) a R
  refine hasDerivAt_supported_compact_integral
    (F := fun x ξ => f (rawConvexClassicalValue a R x ξ))
    (G := fun x ξ => (rawConvexClassicalDerivative a R x ξ : ℂ) *
      deriv f (rawConvexClassicalValue a R x ξ))
    (K := Metric.closedBall (0 : Point d) (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0))
    (isCompact_closedBall _ _) (hf.continuous.comp hc)
    ((Complex.continuous_ofReal.comp hd).mul
      ((contDiff_infty_iff_deriv.mp hf).2.continuous.comp hc)) ?_ ?_ ?_ s
  · intro x ξ
    have h := (((contDiff_infty_iff_deriv.mp hf).1.differentiableAt.hasDerivAt).scomp x
      (hasDerivAt_rawConvexClassicalValue a R x ξ))
    change HasDerivAt (fun y => f (rawConvexClassicalValue a R y ξ)) _ x at h
    simpa only [Complex.real_smul] using h
  · intro x ξ hξ
    have hs := rawConvexReferenceSymbol_supported ha R x ξ
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)
    rw [rawConvexReferenceSymbol_value, Complex.ofReal_eq_zero] at hs
    rw [hs, hf₀]
  · intro x ξ hξ
    have hs := rawConvexDerivativeSymbol_supported ha R x ξ
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)
    rw [rawConvexDerivativeSymbol_value] at hs
    rw [hs, zero_mul]

theorem hasDerivAt_rawConvexRelative_smooth_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    let A := rawConvexDampedNumerator Ω ha R τ hτ
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re) (A x)) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ : Point d, f (rawConvexClassicalValue a R x ξ))
      (operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) *
        rawConvexNumeratorVariation Ω ha R τ hτ s) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ : Point d, (rawConvexClassicalDerivative a R s ξ : ℂ) *
            deriv f (rawConvexClassicalValue a R s ξ)) s :=
  (hasDerivAt_rawConvexDampedNumerator_smooth_trace hf hcomp hf₀ hf' Ω hfinite hpos hd
    ha hR τ hτ s).sub
      ((hasDerivAt_rawConvexClassical_smooth_integral hf hf₀ ha R s).const_mul
        (domainVolume (Ω : Set (Point d)) : ℂ))

end HighDimensionalNeumannPolya
