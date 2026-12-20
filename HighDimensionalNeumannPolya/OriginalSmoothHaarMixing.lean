module

public import HighDimensionalNeumannPolya.OriginalSmoothFrameTrace
public import HighDimensionalNeumannPolya.OriginalSmoothGaussianIntegrability

/-!
Full Haar-to-Gaussian mixing for the actual original smooth functional,
with no angular cutoff. The same polynomial controls the physical error,
the original polynomial mixing, and the Gaussian error. All integrability
is established before comparing integrals. Radial cutoff and positive
damping are fixed, and the threshold precedes every domain and parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_originalSmooth_HaarGaussian_mixing {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            let original := originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f 1
            let gaussian := fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
              originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
                (rawRetainedClassicalValue a R) f (gaussianFrozenDenominator ε t r y)
            Integrable original (frameAverage d) ∧ Integrable gaussian (relativeGaussian d) ∧
              ‖(∫ U, original U ∂frameAverage d) - (∫ y, gaussian y ∂relativeGaussian d)‖ ≤
                η * relativeHeatMass Ω hfinite := by
  let u := rawRetainedRootProfile ha R
  let w := rawRetainedXRootProfile ha R
  let k := rawRetainedSquareProfile ha R
  obtain ⟨DP, hDP⟩ := exists_commonOriginalPolynomial_Gaussian_weighted_approximation
    hf ε ha hδ hT hR u w k τ hτ
  have hζ : 0 < η / 3 := by positivity
  obtain ⟨q, hqjets, hq⟩ := hDP (η / 3) hζ
  have hqzero := originalPolynomial_zeroCoefficients_of_jets q hf₀ hf₁ hqjets
  obtain ⟨DH, hDH⟩ := uniform_originalPolynomial_HaarGaussian_mixing
    ε ha hδ hT hR τ hτ q hqzero.1 hqzero.2 1 hζ
  obtain ⟨DM, hDM⟩ := uniform_originalSmoothFrame_aestronglyMeasurable
    hf hf₀ hf₁ ε ha hδ hT hR τ hτ
  obtain ⟨DI, hDI⟩ := uniform_rawOriginalSmooth_Gaussian_weighted_integrable
    hf hf₀ hf₁ ε ha hδ hT hR τ hτ
  obtain ⟨DS, hDS⟩ := uniform_originalSmooth_isTraceClass
    hf hf₀ hf₁ ε ha hδ hT hR τ hτ
  refine ⟨max DP (max DH (max DM (max DI DS))), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hdP : DP ≤ d := (le_max_left _ _).trans hd
  have hdH : DH ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdM : DM ≤ d := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hdI : DI ≤ d := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  have hdS : DS ≤ d := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  let original := originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f 1
  let polynomial := originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ q.eval 1
  let gaussian := fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
    originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
      (rawRetainedClassicalValue a R) f (gaussianFrozenDenominator ε t r y)
  let gaussianPolynomial := fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
    originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
      (rawRetainedClassicalValue a R) q.eval (gaussianFrozenDenominator ε t r y)
  have hpoly := hDH d hdH Ω hfinite hpos t hδt htT l hl hl2 r hr
  dsimp only at hpoly
  simp only [one_mul] at hpoly
  have heq : retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr 0 0 τ hτ
      (originalPolynomialWordFamily q 1) = polynomial := by
    funext U
    exact (originalSmoothFrameRelativeTrace_polynomial Ω hfinite ε ha hδ hδt hl hR r hr
      τ hτ q hqzero.1 hqzero.2 1 U).symm
  rw [heq] at hpoly
  have hm : AEStronglyMeasurable original (frameAverage d) :=
    hDM d hdM Ω hfinite hpos 1 hδ₁ t hδt htT l hl hl2 r hr
  have hpoint (U : OrthogonalFrame d) :
      ‖polynomial U - original U‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := by
    let Ω' := orthogonalDomain (frameIsometry U).symm Ω
    have hf' : volume (Ω' : Set (Point d)) < (⊤ : ℝ≥0∞) := by
      rw [orthogonalDomain_volume]
      exact hfinite
    have hp' : 0 < volume (Ω' : Set (Point d)) := by
      rw [orthogonalDomain_volume]
      exact hpos
    have herr := (hq d hdP Ω' hf' hp' t hδt htT l hl hl2 r hr).1 1 hδ₁
    rw [relativeHeatMass_orthogonalDomain (frameIsometry U).symm Ω hfinite hf'] at herr
    exact originalSmoothFrameRelativeTrace_polynomial_error Ω hfinite ε ha hδ hδt hl hR r hr
      τ hτ hf.continuous hf₀ q hqzero.1 hqzero.2 1 U herr
  have hiE : Integrable (fun U => polynomial U - original U) (frameAverage d) :=
    (integrable_const ((η / 3) * relativeHeatMass Ω hfinite)).mono'
      (hpoly.1.aestronglyMeasurable.sub hm) (Filter.Eventually.of_forall hpoint)
  have hiO : Integrable original (frameAverage d) :=
    (hpoly.1.sub hiE).congr (Filter.Eventually.of_forall fun U => by
      change polynomial U - (polynomial U - original U) = original U
      ring)
  have hframe : ‖(∫ U, original U ∂frameAverage d) - (∫ U, polynomial U ∂frameAverage d)‖ ≤
      (η / 3) * relativeHeatMass Ω hfinite := by
    rw [norm_sub_rev, ← integral_sub hpoly.1 hiO]
    apply (norm_integral_le_integral_norm _).trans
    have h := integral_mono hiE.norm (integrable_const _) hpoint
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hiG : Integrable gaussian (relativeGaussian d) :=
    (hDI d hdI Ω hfinite hpos t hδt htT r hr).2
  have hiGP : Integrable gaussianPolynomial (relativeGaussian d) := hpoly.2.1
  have hsm := (hDS d hdS Ω hfinite hpos).2
  have hD := gaussianFrozenDenominator_ge ε hδt r hr
  let error := fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
    originalPolynomialRelativeDifference Ω (rawRetainedNumerator Ω ha R τ hτ)
      (rawRetainedClassicalValue a R) f q (gaussianFrozenDenominator ε t r y)
  have he (y : Point d) : gaussianPolynomial y - gaussian y = error y := by
    dsimp only [gaussianPolynomial, gaussian, error]
    rw [← mul_sub, originalTestRelativeTrace_polynomial_sub Ω
      (rawRetainedNumerator Ω ha R τ hτ) (rawRetainedClassicalValue a R) f q
      (gaussianFrozenDenominator ε t r y)
      (rawRetainedNumerator_originalPolynomial_trace_paths Ω hfinite ha R τ hτ
        q hqzero.1 hqzero.2 _).1 (hsm _ (hD y))
      (rawRetainedClassical_originalTest_integrable ha R q.continuous
        ((q.coeff_zero_eq_eval_zero).symm.trans hqzero.1) _)
      (rawRetainedClassical_originalTest_integrable ha R hf.continuous hf₀ _)]
  have herr := hq d hdP Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hbc : radialThreeWeightClassicalValue (d := d) 0 u w k =
      rawRetainedClassicalValue a R := by
    funext ξ
    exact radialThreeWeightClassicalValue_eq_rawRetained ha R ξ
  rw [hbc] at herr
  have hnE : ‖∫ y, error y ∂relativeGaussian d‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := by
    simpa only [error, rawRetainedNumerator, u, w, k, physicalRegularization] using herr.2.2.2
  have hgauss : ‖(∫ y, gaussianPolynomial y ∂relativeGaussian d) -
      (∫ y, gaussian y ∂relativeGaussian d)‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := by
    rw [← integral_sub hiGP hiG]
    simp_rw [he]
    exact hnE
  refine ⟨hiO, hiG, ?_⟩
  change ‖(∫ U, original U ∂frameAverage d) - (∫ y, gaussian y ∂relativeGaussian d)‖ ≤ _
  calc
    _ = ‖((∫ U, original U ∂frameAverage d) - (∫ U, polynomial U ∂frameAverage d)) +
        (((∫ U, polynomial U ∂frameAverage d) - (∫ y, gaussianPolynomial y ∂relativeGaussian d)) +
          ((∫ y, gaussianPolynomial y ∂relativeGaussian d) - (∫ y, gaussian y ∂relativeGaussian d)))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (η / 3) * relativeHeatMass Ω hfinite +
        ((η / 3) * relativeHeatMass Ω hfinite + (η / 3) * relativeHeatMass Ω hfinite) :=
      add_le_add hframe ((norm_add_le _ _).trans (add_le_add hpoly.2.2 hgauss))
    _ = _ := by ring

end HighDimensionalNeumannPolya
