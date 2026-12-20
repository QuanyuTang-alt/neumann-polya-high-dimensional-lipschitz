module

public import HighDimensionalNeumannPolya.SourceAngularMean

/-!
The genuine single-angular-factor source-word mixing formula. Angular
averaging and scalar radial transport are both proved estimates. No
mixing assumption is consumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem gaussianAngularMean_norm_le (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    ‖gaussianAngularMean ε r a‖ ≤ ‖a‖ := by
  unfold gaussianAngularMean
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := relativeGaussian d) (f := angularProfile ε r a)
      (Filter.Eventually.of_forall (fun y => a.norm_coe_le_norm _))

def sourceRadialScalarTransportConstant (V : ℝ) (τ : ℝ≥0)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) : ℝ :=
  Real.exp V ^ 2 * V * sourceRadialDerivativeErrorConstant V τ a as

theorem sourceRadialScalarTransportConstant_nonneg {V : ℝ} (hV : 0 ≤ V)
    (τ : ℝ≥0) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    0 ≤ sourceRadialScalarTransportConstant V τ a as := by
  unfold sourceRadialScalarTransportConstant
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hV)
    (sourceRadialDerivativeErrorConstant_nonneg hV τ a as)

theorem uniform_sourceSingleAngularMixing {V : ℝ} (hV : 0 ≤ V)
    (K ε : ℝ≥0) (x y : SourceRadialLetter) (xs : List SourceRadialLetter)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, LipschitzWith K a →
            ∀ v : ℝ, |v| ≤ V →
              ‖(∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a (x :: y :: xs) U
                ∂frameAverage d) -
                  (gaussianAngularMean ε r a : ℂ) * (Real.exp v : ℂ) *
                    sourceRadialRelativeTrace Ω 0 τ hτ x y xs‖ ≤
                      (sourceAngularMeanConstant V τ K ε x y xs / Real.sqrt d +
                        ‖a‖ * sourceRadialScalarTransportConstant V τ x (y :: xs) / d) *
                          relativeHeatMass Ω hfinite := by
  obtain ⟨DA, hDA4, hDA⟩ := uniform_sourceAngularMean hV K ε x y xs τ hτ
  obtain ⟨DR, _, hDR⟩ := uniform_sourceRadialScalarTransport hV τ hτ x y xs
  refine ⟨max DA DR, hDA4.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos r hr a ha v hv
  have hdA := (le_max_left DA DR).trans hd
  have hdR := (le_max_right DA DR).trans hd
  have hmean := hDA d hdA Ω hfinite hpos r hr a ha v hv
  have hrad := hDR d hdR Ω hfinite hpos v hv
  have hgauss : ‖(gaussianAngularMean ε r a : ℂ)‖ ≤ ‖a‖ := by
    simpa only [Complex.norm_real] using gaussianAngularMean_norm_le ε r a
  calc
    _ = ‖((∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a (x :: y :: xs) U
        ∂frameAverage d) -
      (gaussianAngularMean ε r a : ℂ) * sourceRadialRelativeTrace Ω v τ hτ x y xs) +
      (gaussianAngularMean ε r a : ℂ) *
        (sourceRadialRelativeTrace Ω v τ hτ x y xs -
          (Real.exp v : ℂ) * sourceRadialRelativeTrace Ω 0 τ hτ x y xs)‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (sourceAngularMeanConstant V τ K ε x y xs / Real.sqrt d) * relativeHeatMass Ω hfinite +
        ‖a‖ * (((Real.exp V ^ 2 * V * sourceRadialDerivativeErrorConstant V τ x (y :: xs)) / d) *
          relativeHeatMass Ω hfinite) :=
      add_le_add hmean ((norm_mul_le _ _).trans
        (mul_le_mul hgauss hrad (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by unfold sourceRadialScalarTransportConstant; ring

theorem uniform_sourceSingleAngularMixing_smallError {V : ℝ} (hV : 0 ≤ V)
    (A K ε : ℝ≥0) (x y : SourceRadialLetter) (xs : List SourceRadialLetter)
    (τ : ℝ≥0) (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, ‖a‖ ≤ A → LipschitzWith K a →
            ∀ v : ℝ, |v| ≤ V →
              ‖(∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a (x :: y :: xs) U
                ∂frameAverage d) -
                  (gaussianAngularMean ε r a : ℂ) * (Real.exp v : ℂ) *
                    sourceRadialRelativeTrace Ω 0 τ hτ x y xs‖ ≤
                      δ * relativeHeatMass Ω hfinite := by
  obtain ⟨DA, hDA⟩ := uniform_sourceAngularMean_smallError hV K ε x y xs τ hτ
    (half_pos hδ)
  have he : 0 < δ / (2 * ((A : ℝ) + 1)) := div_pos hδ (by positivity)
  obtain ⟨DR, hDR⟩ := uniform_sourceRadialScalarTransport_smallError hV τ hτ x y xs he
  refine ⟨max 4 (max DA DR), ?_⟩
  intro d hd Ω hfinite hpos r hr a ha hKa v hv
  have hd4 := (le_max_left 4 (max DA DR)).trans hd
  have hda := (le_max_left DA DR).trans ((le_max_right 4 (max DA DR)).trans hd)
  have hdr := (le_max_right DA DR).trans ((le_max_right 4 (max DA DR)).trans hd)
  have hmean := hDA d hda Ω hfinite hpos r hr a hKa v hv
  have hrad := hDR d hdr Ω hfinite hpos v hv
  have hgauss : ‖(gaussianAngularMean ε r a : ℂ)‖ ≤ A := by
    have hn : ‖(gaussianAngularMean ε r a : ℂ)‖ ≤ ‖a‖ := by
      simpa only [Complex.norm_real] using gaussianAngularMean_norm_le ε r a
    exact hn.trans ha
  have hscalar : (A : ℝ) * (δ / (2 * ((A : ℝ) + 1))) ≤ δ / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * ((A : ℝ) + 1))).mpr
    nlinarith only [hδ]
  have hsmall : ‖(gaussianAngularMean ε r a : ℂ) *
      (sourceRadialRelativeTrace Ω v τ hτ x y xs -
        (Real.exp v : ℂ) * sourceRadialRelativeTrace Ω 0 τ hτ x y xs)‖ ≤
          (δ / 2) * relativeHeatMass Ω hfinite :=
    ((norm_mul_le (gaussianAngularMean ε r a : ℂ) _).trans
      (mul_le_mul hgauss hrad (norm_nonneg _) A.coe_nonneg)).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hscalar (relativeHeatMass_nonneg Ω hfinite hpos hd4))
  calc
    _ = ‖((∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a (x :: y :: xs) U
        ∂frameAverage d) -
      (gaussianAngularMean ε r a : ℂ) * sourceRadialRelativeTrace Ω v τ hτ x y xs) +
      (gaussianAngularMean ε r a : ℂ) *
        (sourceRadialRelativeTrace Ω v τ hτ x y xs -
          (Real.exp v : ℂ) * sourceRadialRelativeTrace Ω 0 τ hτ x y xs)‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (δ / 2) * relativeHeatMass Ω hfinite + (δ / 2) * relativeHeatMass Ω hfinite :=
      add_le_add hmean hsmall
    _ = _ := by ring

end HighDimensionalNeumannPolya
