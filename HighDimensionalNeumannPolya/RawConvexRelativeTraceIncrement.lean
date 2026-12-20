module

public import HighDimensionalNeumannPolya.RawConvexRelativeTraceBound
public import Mathlib.Analysis.Calculus.MeanValue

/-!
The relative trace at consecutive raw radial cutoffs. Both endpoints use
the same positive damping parameter and the uniform dimension bound d >= 4.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawRetainedRelativeSmoothTrace (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℂ) : ℂ :=
  operatorTrace (cfc (fun z : ℂ => f z.re) (rawRetainedNumerator Ω ha R τ hτ)) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ : Point d, f (rawRetainedClassicalValue a R ξ)

theorem rawRelativeTrace_increment_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R : ℝ}
    (ha : 0 < a) (hR : 1 ≤ R) (haR : a ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) :
    ‖rawRetainedRelativeSmoothTrace Ω ha (2 * R) τ hτ f -
        rawRetainedRelativeSmoothTrace Ω ha R τ hτ f‖ ≤
      rawRelativeDerivativeConstant a ha R τ p q f * relativeHeatMass Ω hfinite := by
  let A := rawConvexDampedNumerator Ω ha R τ hτ
  let g (s : ℝ) := operatorTrace (cfc (fun z : ℂ => f z.re) (A s)) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ : Point d, f (rawConvexClassicalValue a R s ξ)
  let D (s : ℝ) := operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) *
      rawConvexNumeratorVariation Ω ha R τ hτ s) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ : Point d, (rawConvexClassicalDerivative a R s ξ : ℂ) *
        deriv f (rawConvexClassicalValue a R s ξ)
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (D s) s ∧ ‖D s‖ ≤
        rawRelativeDerivativeConstant a ha R τ p q f * relativeHeatMass Ω hfinite :=
    rawRelative_smooth_trace_derivative_bound hf hcomp hf₀ hf' hf'' p hp q hq Ω hfinite hpos
      hd ha hR haR hs.1 hs.2 τ hτ
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs => (hderiv s hs).1.hasDerivWithinAt)
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).2)
  have hg₀ : g 0 = rawRetainedRelativeSmoothTrace Ω ha R τ hτ f := by
    simp only [g, A, rawRetainedRelativeSmoothTrace, rawConvexDampedNumerator_zero,
      (rawConvexClassicalValue_endpoints a R _).1]
  have hg₁ : g 1 = rawRetainedRelativeSmoothTrace Ω ha (2 * R) τ hτ f := by
    simp only [g, A, rawRetainedRelativeSmoothTrace, rawConvexDampedNumerator_one,
      (rawConvexClassicalValue_endpoints a R _).2]
  rw [hg₀, hg₁] at h
  exact h

theorem uniform_rawRetainedRelativeSmoothTrace_increment {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q) {a : ℝ} (ha : 0 < a)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ R : ℝ, 1 ≤ R → a ≤ R →
          ‖rawRetainedRelativeSmoothTrace Ω ha (2 * R) τ hτ f -
              rawRetainedRelativeSmoothTrace Ω ha R τ hτ f‖ ≤
            C * Real.exp (-(fullWeightExponent 0 / 32) * R) * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, hdecay⟩ := cutoffExponential_rawRelativeDerivative a ha τ p q f
  refine ⟨C, hC, ?_⟩
  intro d hd Ω hfinite hpos R hR haR
  have h := rawRelativeTrace_increment_bound hf hcomp hf₀ hf' hf'' p hp q hq
    Ω hfinite hpos hd ha hR haR τ hτ
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hdecay R (by linarith))) (relativeHeatMass_nonneg Ω hfinite hpos hd))

end HighDimensionalNeumannPolya
