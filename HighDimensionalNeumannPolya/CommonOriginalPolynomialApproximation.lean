module

public import HighDimensionalNeumannPolya.RawRetainedRadialNumerator
public import HighDimensionalNeumannPolya.CutoffPolynomialRelativeTraceApproximation

/-!
One test polynomial approximates both the physical retained numerator
and the original zero-shift radial numerator. A common spectral cutoff
is removed exactly in both functional calculi and classical integrals.
The dimension threshold precedes every approximation tolerance.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalPolynomialOperatorDifference (A : FreeL2 d →L[ℂ] FreeL2 d)
    (f : ℝ → ℝ) (q : ℝ[X]) (κ : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  cfc (fun z : ℂ => (rescaledRealTest (fun x => q.eval x) κ z.re : ℂ)) A -
    cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A

def originalPolynomialRelativeDifference (Ω : Opens (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) (b : Point d → ℝ)
    (f : ℝ → ℝ) (q : ℝ[X]) (κ : ℝ) : ℂ :=
  operatorTrace (originalPolynomialOperatorDifference A f q κ) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ, ((rescaledRealTest (fun x => q.eval x) κ (b ξ) : ℂ) -
        (rescaledRealTest f κ (b ξ) : ℂ))

theorem originalPolynomial_error_of_cutoff {f : ℝ → ℝ} (hf : Continuous f)
    (q : ℝ[X]) (κ : ℝ) (M : ℝ≥0) (Ω : Opens (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) (b : Point d → ℝ)
    (hA : ‖A‖ ≤ M) (hb : ∀ ξ, |b ξ| ≤ M) {C : ℝ}
    (hcut : IsTraceClass (cfc (fun z : ℂ =>
        cutoffRescaledPolynomialError (spectralTestCutoff M) f q κ z.re) A) ∧
      ‖operatorTrace (cfc (fun z : ℂ =>
          cutoffRescaledPolynomialError (spectralTestCutoff M) f q κ z.re) A) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, cutoffRescaledPolynomialError (spectralTestCutoff M) f q κ (b ξ)‖ ≤ C) :
    IsTraceClass (originalPolynomialOperatorDifference A f q κ) ∧
      ‖originalPolynomialRelativeDifference Ω A b f q κ‖ ≤ C := by
  have hop := cfc_cutoffRescaledPolynomialError hf q κ M hA
  have he : (fun ξ : Point d => cutoffRescaledPolynomialError
      (spectralTestCutoff M) f q κ (b ξ)) =
      fun ξ : Point d => (rescaledRealTest (fun x => q.eval x) κ (b ξ) : ℂ) -
        (rescaledRealTest f κ (b ξ) : ℂ) := by
    funext ξ
    exact cutoffRescaledPolynomialError_classical f q κ M (hb ξ)
  have hint := congrArg (fun g : Point d → ℂ => ∫ ξ, g ξ) he
  rw [hop, hint] at hcut
  exact hcut

set_option maxHeartbeats 1000000 in
theorem exists_commonOriginalPolynomial_relativeTrace_approximation {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (u w k : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, ∀ η : ℝ, 0 < η → ∃ q : ℝ[X],
      (∀ n ≤ 4, iteratedDeriv n (fun x => q.eval x) 0 = iteratedDeriv n f 0) ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
        (∀ κ : ℝ, δ ≤ κ → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
          ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
          ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
          let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
          IsTraceClass (originalPolynomialOperatorDifference A f q κ) ∧
            ‖originalPolynomialRelativeDifference Ω A
              (fixedLowXClassicalValue ε a t l R r) f q κ‖ ≤
                η * relativeHeatMass Ω hfinite) ∧
        (∀ κ : ℝ, δ ≤ κ →
          let A := radialThreeWeightNumerator Ω 0 u w k τ hτ
          IsTraceClass (originalPolynomialOperatorDifference A f q κ) ∧
            ‖originalPolynomialRelativeDifference Ω A
              (radialThreeWeightClassicalValue 0 u w k) f q κ‖ ≤
                η * relativeHeatMass Ω hfinite) := by
  obtain ⟨Dr, hDr⟩ := uniform_zeroShiftRadial_small_relative_trace u w k
  obtain ⟨Dp, hDp⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  let D := max (max Dp Dr) 4
  let Kp := fixedLowXSmallTestTraceConstant ε a ha δ T R
  let Kr := radialSmallTestTraceConstant (radialThreeWeightSupportRadius u w k) u w k
  have hKp : 0 ≤ Kp := fixedLowXSmallTestTraceConstant_nonneg ε ha hδ hT hR
  have hKr : 0 ≤ Kr := radialSmallTestTraceConstant_nonneg _ u w k
  let M : ℝ≥0 := ⟨max (fixedLowXDampedNormBound δ R τ)
    (radialThreeWeightNormBound u w k τ),
      le_trans (fixedLowXDampedNormBound_nonneg hδ hR τ) (le_max_left _ _)⟩
  have hMp : fixedLowXDampedNormBound δ R τ ≤ (M : ℝ) := le_max_left _ _
  have hMr : radialThreeWeightNormBound u w k τ ≤ (M : ℝ) := le_max_right _ _
  refine ⟨D, ?_⟩
  intro η hη
  have hden : 0 < Kp + Kr + 1 := by linarith only [hKp, hKr]
  let ζ := η / (Kp + Kr + 1)
  have hζ : 0 < ζ := div_pos hη hden
  obtain ⟨q, hq₀, hq⟩ := exists_cutoffPolynomial_small_fourier hf
    (spectralTestCutoff_smooth M) (M := (M : ℝ) + 2) (δ := δ) (ε := ζ)
    (by positivity) hδ hζ (spectralTestCutoff_support M)
  have hζp : ζ * Kp ≤ η := by
    calc
      _ ≤ ζ * (Kp + Kr + 1) := mul_le_mul_of_nonneg_left (by linarith only [hKr]) hζ.le
      _ = η := div_mul_cancel₀ _ hden.ne'
  have hζr : ζ * Kr ≤ η := by
    calc
      _ ≤ ζ * (Kp + Kr + 1) := mul_le_mul_of_nonneg_left (by linarith only [hKp]) hζ.le
      _ = η := div_mul_cancel₀ _ hden.ne'
  refine ⟨q, hq₀, ?_⟩
  intro d hd Ω hfinite hpos
  have hd4 : 4 ≤ d := (le_max_right (max Dp Dr) 4).trans hd
  have hdDr : Dr ≤ d := (le_max_right Dp Dr).trans ((le_max_left _ 4).trans hd)
  have hDpd : (Dp : ℝ) ≤ d := by
    exact_mod_cast (le_max_left Dp Dr).trans ((le_max_left _ 4).trans hd)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have he (κ : ℝ) (hκ : δ ≤ κ) := hq κ hκ
  have hederiv (κ : ℝ) (hκ : δ ≤ κ) (x : ℝ) :
      ‖deriv (cutoffRescaledPolynomialError (spectralTestCutoff M) f q κ) x‖ ≤ ζ := by
    simpa only [iteratedDeriv_one] using (he κ hκ).2.2.2.2.1 1 (by norm_num) x
  constructor
  · intro κ hκ t hδt htT l hl hl2 r hr
    dsimp only
    obtain ⟨he, hcomp, he₀, he'₀, _, heFourier⟩ := he κ hκ
    have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
        1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
      have ht : 0 < t := hδ.trans_le hδt
      rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
      linarith only [hDp, hDpd, htT]
    have h := fixedLowXDampedNumerator_relative_trace_bound he hcomp.deriv he₀ he'₀
      ⟨ζ, hζ.le⟩ (hederiv κ hκ) Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR hp r hr τ hτ
    have hsmall := fixedLowXRelativeTraceConstant_le_small_test (T := T) ε ha hδ hR
      _ ⟨ζ, hζ.le⟩ heFourier
    have hcut := And.intro h.1 (h.2.trans (mul_le_mul_of_nonneg_right (hsmall.trans hζp) hB))
    exact originalPolynomial_error_of_cutoff hf.continuous q κ M Ω _ _
      ((norm_fixedLowXDampedNumerator_le Ω ε ha hδ hδt hl hR r hr τ hτ).trans hMp)
      (fun ξ => (fixedLowXClassicalValue_abs_le_damped ε ha hδ hδt hl hR r hr τ ξ).trans hMp)
      hcut
  · intro κ hκ
    dsimp only
    obtain ⟨he, hcomp, he₀, he'₀, _, heFourier⟩ := he κ hκ
    have h := hDr d hdDr Ω hfinite hpos
      (cutoffRescaledPolynomialError (spectralTestCutoff M) f q κ)
      he hcomp.deriv he₀ he'₀ ⟨ζ, hζ.le⟩ (hederiv κ hκ) heFourier τ hτ
    have hcut := And.intro h.1 (h.2.trans (mul_le_mul_of_nonneg_right hζr hB))
    exact originalPolynomial_error_of_cutoff hf.continuous q κ M Ω _ _
      ((norm_radialThreeWeightNumerator_le Ω 0 u w k τ hτ).trans hMr)
      (fun ξ => (radialThreeWeightClassicalValue_abs_le 0 u w k τ ξ).trans hMr) hcut

end HighDimensionalNeumannPolya
