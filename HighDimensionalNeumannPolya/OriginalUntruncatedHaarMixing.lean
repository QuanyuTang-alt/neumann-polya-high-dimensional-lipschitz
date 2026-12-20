module

public import HighDimensionalNeumannPolya.OriginalUntruncatedGaussianTrace
public import HighDimensionalNeumannPolya.OriginalSmoothFrameAverages

/-!
The original Haar--Gaussian smooth comparison with no radial or angular
cutoff. Positive damping is fixed. Both integrals are genuine Bochner
integrals, and the dimension threshold precedes every physical instance.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem exists_two_exponential_cutoff_accuracy (C D a : ℝ) {γ θ η : ℝ}
    (hγ : 0 < γ) (hθ : 0 < θ) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ a ≤ R ∧ C * Real.exp (-γ * R) ≤ η ∧
      D * Real.exp (-θ * R) ≤ η := by
  have hdecay (b : ℝ) (hb : 0 < b) (K : ℝ) :
      Filter.Tendsto (fun R : ℝ => K * Real.exp (-b * R)) Filter.atTop (𝓝 0) := by
    have hs : Filter.Tendsto (fun R : ℝ => b * R) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos hb).mpr Filter.tendsto_id
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs).const_mul K
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp ((hdecay γ hγ C).eventually (gt_mem_nhds hη))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp ((hdecay θ hθ D).eventually (gt_mem_nhds hη))
  refine ⟨max 1 (max a (max R₁ R₂)), le_max_left _ _, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (hR₁ _ ((le_max_left R₁ R₂).trans
      ((le_max_right a _).trans (le_max_right 1 _)))).le
  · exact (hR₂ _ ((le_max_right R₁ R₂).trans
      ((le_max_right a _).trans (le_max_right 1 _)))).le

theorem uniform_originalUntruncatedSmooth_HaarGaussian_mixing {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hδT : δ ≤ T) (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            let original := originalUntruncatedSmoothFrameRelativeTrace Ω ε ha
              (hδ.trans_le hδt) hl r hr τ hτ f
            let gaussian := rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f
            Integrable original (frameAverage d) ∧ Integrable gaussian (relativeGaussian d) ∧
              ‖(∫ U, original U ∂frameAverage d) - (∫ y, gaussian y ∂relativeGaussian d)‖ ≤
                η * relativeHeatMass Ω hfinite := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  obtain ⟨CF, hCF, hF⟩ := uniform_originalSmoothFrame_average_radial_tail
    hf hc hf₀ hf₁ hf₂ ε ha hδ hδ₁ hδT τ hτ
  obtain ⟨CG, hCG, DG, hG⟩ := uniform_rawOriginalGaussian_integrable_radialTail
    hf hc hf₀ hf₁ hf₂ ε ha hδ hT τ hτ
  have hζ : 0 < η / 3 := by positivity
  obtain ⟨R, hR, haR, hCFsmall, hCGsmall⟩ := exists_two_exponential_cutoff_accuracy CF CG a
    (γ := fullWeightExponent ε / 32) (θ := fullWeightExponent 0 / 32)
    (div_pos (fullWeightExponent_pos ε) (by norm_num))
    (div_pos (fullWeightExponent_pos 0) (by norm_num)) hζ
  obtain ⟨DF, hDF⟩ := hF R hR haR
  have hR0 := zero_le_one.trans hR
  obtain ⟨DM, hDM⟩ := uniform_originalSmooth_HaarGaussian_mixing
    hf hf₀ hf₁ ε ha hδ hδ₁ hT hR0 τ hτ hζ
  refine ⟨max 4 (max DF (max DG DM)), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hd' := (le_max_right _ _).trans hd
  have hf := hDF d ((le_max_left _ _).trans hd') Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hg := hG d ((le_max_left _ _).trans ((le_max_right _ _).trans hd'))
    Ω hfinite hpos t hδt htT r hr R hR haR
  have hm := hDM d ((le_max_right _ _).trans ((le_max_right _ _).trans hd'))
    Ω hfinite hpos t hδt htT l hl hl2 r hr
  dsimp only at hf hg hm ⊢
  have hB : 0 ≤ relativeHeatMass Ω hfinite :=
    relativeHeatMass_nonneg Ω hfinite hpos ((le_max_left _ _).trans hd)
  have hframe := hf.2.2.trans (mul_le_mul_of_nonneg_right hCFsmall hB)
  have hgauss := hg.2.2.trans (mul_le_mul_of_nonneg_right hCGsmall hB)
  let A := ∫ U, originalUntruncatedSmoothFrameRelativeTrace Ω ε ha
    (hδ.trans_le hδt) hl r hr τ hτ f U ∂frameAverage d
  let B := ∫ U, originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR0 r hr τ hτ f 1 U ∂frameAverage d
  let C := ∫ y, rawRetainedOriginalGaussianTrace Ω ε ha R t r τ hτ f y ∂relativeGaussian d
  let D := ∫ y, rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f y ∂relativeGaussian d
  have hAB : ‖A - B‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := hframe
  have hBC : ‖B - C‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := hm.2.2
  have hCD : ‖C - D‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := by
    rw [norm_sub_rev]
    exact hgauss
  refine ⟨hf.1, hg.1, ?_⟩
  change ‖A - D‖ ≤ _
  calc
    _ = ‖(A - B) + ((B - C) + (C - D))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (η / 3) * relativeHeatMass Ω hfinite +
        ((η / 3) * relativeHeatMass Ω hfinite + (η / 3) * relativeHeatMass Ω hfinite) :=
      add_le_add hAB ((norm_add_le _ _).trans (add_le_add hBC hCD))
    _ = _ := by ring

end HighDimensionalNeumannPolya
