module

public import HighDimensionalNeumannPolya.ConvexRelativeTraceBound
public import Mathlib.Analysis.Calculus.MeanValue

/-!
The actual relative smooth trace at consecutive radial cutoffs. The
endpoint bound follows from the proved literal derivative, keeping the
same positive damping parameter at both endpoints.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedLowXRelativeSmoothTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℂ) : ℂ :=
  operatorTrace (cfc (fun z : ℂ => f z.re)
    (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ)) -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, f (fixedLowXClassicalValue ε a t l R r ξ)

theorem convexClassicalValue_endpoints (ε : ℝ≥0) (a t l R : ℝ) (r ξ : Point d) :
    convexClassicalValue ε a t l R 0 r ξ = fixedLowXClassicalValue ε a t l R r ξ ∧
      convexClassicalValue ε a t l R 1 r ξ = fixedLowXClassicalValue ε a t l (2 * R) r ξ := by
  simp only [convexClassicalValue, fixedLowXClassicalValue, radialCutoffInterpolation_zero,
    radialCutoffInterpolation_one]
  exact ⟨rfl, rfl⟩

theorem convexRelativeTrace_increment_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp' : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (haR : a ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ‖fixedLowXRelativeSmoothTrace Ω ε a ha δ t l (2 * R) hδ hδt hl (by linarith) r hr τ hτ f -
        fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R hδ hδt hl (by linarith) r hr τ hτ f‖ ≤
      convexRelativeDerivativeConstant ε a ha δ T R τ p q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ
  let g (s : ℝ) := operatorTrace (cfc (fun z : ℂ => f z.re) (A s)) -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, f (convexClassicalValue ε a t l R s r ξ)
  let D (s : ℝ) := operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) *
      convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ, (convexClassicalDerivative ε a t l R s r ξ : ℂ) *
        deriv f (convexClassicalValue ε a t l R s r ξ)
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (D s) s ∧ ‖D s‖ ≤
        convexRelativeDerivativeConstant ε a ha δ T R τ p q f * relativeHeatMass Ω hfinite :=
    convexRelative_smooth_trace_derivative_bound hf hcomp hf₀ hf' hf'' p hp' q hq Ω hfinite hpos
      hd ε ha hδ hδt htT hl hl2 hR haR hs.1 hs.2 hp r hr τ hτ
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs => (hderiv s hs).1.hasDerivWithinAt)
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).2)
  have hA := convexDampedNumerator_endpoints Ω ε ha hδ hδt hl hR0 r hr τ hτ
  have hg₀ : g 0 = fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ f := by
    simp only [g, A, fixedLowXRelativeSmoothTrace, hA.1,
      (convexClassicalValue_endpoints ε a t l R r _).1]
  have hg₁ : g 1 = fixedLowXRelativeSmoothTrace Ω ε a ha δ t l (2 * R)
      hδ hδt hl (by linarith) r hr τ hτ f := by
    simp only [g, A, fixedLowXRelativeSmoothTrace, hA.2,
      (convexClassicalValue_endpoints ε a t l R r _).2]
  rw [hg₀, hg₁] at h
  exact h

theorem uniform_fixedLowXRelativeSmoothTrace_increment {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp' : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
              ∀ R : ℝ, ∀ hR : 1 ≤ R, a ≤ R → ∀ r : Point d,
                ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                  ‖fixedLowXRelativeSmoothTrace Ω ε a ha δ t l (2 * R)
                      hδ hδt hl (by linarith) r hr τ hτ f -
                    fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R
                      hδ hδt hl (by linarith) r hr τ hτ f‖ ≤
                    C * Real.exp (-(fullWeightExponent ε / 32) * R) *
                      relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, hdecay⟩ := cutoffExponential_convexRelativeDerivative ε a ha δ T τ p q f
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨C, max D 4, hC, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR haR r hr
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  have h := convexRelativeTrace_increment_bound hf hcomp hf₀ hf' hf'' p hp' q hq
    Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR haR hp r hr τ hτ
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hdecay R (by linarith))) (relativeHeatMass_nonneg Ω hfinite hpos hd4))

end HighDimensionalNeumannPolya
