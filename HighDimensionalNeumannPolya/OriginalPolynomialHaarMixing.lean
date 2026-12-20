module

public import HighDimensionalNeumannPolya.OrthogonalSymbolMeasurability
public import HighDimensionalNeumannPolya.RetainedGaussianFamilyTail

/-!
Full Haar-to-Gaussian mixing for actual original finite retained families,
with the angular cutoff removed on both sides. The dimension threshold
precedes every domain and all parameters. The polynomial specialization
uses the manuscript's actual Gaussian denominator and exponential factor.
The radial cutoff and positive damping are still fixed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_retainedOriginalFamily_HaarGaussian_mixing (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (τ : ℝ≥0) (hτ : 0 < τ) (ws : List (ℂ × List RetainedRadialCoefficient))
    (hws : ∀ w ∈ ws, 2 ≤ w.2.length) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            Integrable (retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr 0 0 τ hτ ws)
              (frameAverage d) ∧
            Integrable (retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ ws) (relativeGaussian d) ∧
            ‖(∫ U, retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr 0 0 τ hτ ws U
                ∂frameAverage d) -
              (∫ y, retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ ws y ∂relativeGaussian d)‖ ≤
                η * relativeHeatMass Ω hfinite := by
  have hζ : 0 < η / 3 := by positivity
  obtain ⟨GC, hGC, DC, hDC⟩ := exists_retainedGFrameFamily_cutoff_removal ε ha hδ hR
    τ hτ ws hws hζ
  obtain ⟨GG, hGG, DG, hDG⟩ := uniform_retainedGaussianFamily_cutoff_removal ε ha hδ R T
    τ hτ ws hws hζ
  let G := max GC GG
  have hG : 0 ≤ G := hGC.trans (le_max_left _ _)
  obtain ⟨DM, hDM⟩ := uniform_retainedGFamily_originalMixing ε ha hδ hR hT hG
    τ hτ ws hws hζ
  obtain ⟨DI, hDI⟩ := uniform_retainedGFrameFamily_eq_original hR
  refine ⟨max 4 (max DC (max DG (max DM DI))), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdC : DC ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdG : DG ≤ d := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hdM : DM ≤ d := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  have hdI : DI ≤ d := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  let original := retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr 0 0 τ hτ ws
  let cutoff := retainedGFamilyOriginalTrace Ω ε ha hδ t R T G r τ hτ ws
  let transported := retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ ws
  let gaussian := retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ ws
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hmix := hDM d hdM Ω hfinite hpos t hδt htT r hr
  have hgauss := hDG G (le_max_right _ _) d hdG Ω hfinite hpos t hδt htT r hr
  have hpoint (U : OrthogonalFrame d) :
      ‖original U - cutoff U‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := by
    have h := hDC G (le_max_left _ _) d hdC Ω hfinite hpos t hδt htT l hl hl2 r hr U
    rw [retainedGFrameFamilyRelativeTrace_zero_independent Ω ε ha hδ hδt hl hR r hr G 0
      τ hτ ws U, hDI d hdI Ω ε a δ ha hδ T G hT hG t hδt htT l hl r hr τ hτ ws U] at h
    exact h
  have hm : AEStronglyMeasurable original (frameAverage d) :=
    retainedGFrameFamilyRelativeTrace_aestronglyMeasurable Ω hfinite ε ha hδ hδt hl hR r hr
      0 0 τ hτ ws hws
  have hiE : Integrable (fun U => original U - cutoff U) (frameAverage d) :=
    (integrable_const ((η / 3) * relativeHeatMass Ω hfinite)).mono'
      (hm.sub hmix.1.aestronglyMeasurable) (Filter.Eventually.of_forall hpoint)
  have hiO : Integrable original (frameAverage d) :=
    (hiE.add hmix.1).congr (Filter.Eventually.of_forall fun U => by
      change original U - cutoff U + cutoff U = original U
      ring)
  have hcut :
      ‖(∫ U, original U ∂frameAverage d) - (∫ U, cutoff U ∂frameAverage d)‖ ≤
        (η / 3) * relativeHeatMass Ω hfinite := by
    rw [← integral_sub hiO hmix.1]
    apply (norm_integral_le_integral_norm _).trans
    have h := integral_mono hiE.norm (integrable_const _) hpoint
    simpa only [integral_const, probReal_univ, one_smul] using h
  refine ⟨hiO, hgauss.1, ?_⟩
  change ‖(∫ U, original U ∂frameAverage d) - (∫ y, gaussian y ∂relativeGaussian d)‖ ≤ _
  calc
    _ = ‖((∫ U, original U ∂frameAverage d) - (∫ U, cutoff U ∂frameAverage d)) +
        (((∫ U, cutoff U ∂frameAverage d) - (∫ y, transported y ∂relativeGaussian d)) +
          ((∫ y, transported y ∂relativeGaussian d) - (∫ y, gaussian y ∂relativeGaussian d)))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (η / 3) * relativeHeatMass Ω hfinite +
        ((η / 3) * relativeHeatMass Ω hfinite + (η / 3) * relativeHeatMass Ω hfinite) :=
      add_le_add hcut ((norm_add_le _ _).trans (add_le_add hmix.2.2
        (by simpa only [norm_sub_rev] using hgauss.2.2)))
    _ = _ := by ring

theorem uniform_originalPolynomial_HaarGaussian_mixing (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0)
    (κ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            let original := retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr 0 0 τ hτ
              (originalPolynomialWordFamily q κ)
            let gaussian := fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
              originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
                (rawRetainedClassicalValue a R) q.eval (κ * gaussianFrozenDenominator ε t r y)
            Integrable original (frameAverage d) ∧ Integrable gaussian (relativeGaussian d) ∧
              ‖(∫ U, original U ∂frameAverage d) - (∫ y, gaussian y ∂relativeGaussian d)‖ ≤
                η * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := uniform_retainedOriginalFamily_HaarGaussian_mixing ε ha hδ hT hR
    τ hτ (originalPolynomialWordFamily q κ) (originalPolynomialWordFamily_length q κ) hη
  refine ⟨D, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have h := hD d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have he : retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ (originalPolynomialWordFamily q κ) =
      fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) *
        originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
          (rawRetainedClassicalValue a R) q.eval (κ * gaussianFrozenDenominator ε t r y) := by
    funext y
    exact originalPolynomialRawFamilyGaussian_eq Ω hfinite ε ha t R r y τ hτ q hq₀ hq₁ κ
  rw [he] at h
  exact h

end HighDimensionalNeumannPolya
