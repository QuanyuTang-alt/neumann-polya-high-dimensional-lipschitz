module

public import HighDimensionalNeumannPolya.OriginalGaussianDampingReplacement
public import HighDimensionalNeumannPolya.OriginalUntruncatedHaarMixing

/-!
The original squared-position Haar--Gaussian comparison. No radial,
angular or damping parameter remains in the two compared functionals.
The dimension threshold is chosen before every domain and physical row.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem exists_positive_small_damping {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 ∧ (τ : ℝ) * K ≤ η := by
  have hden : 0 < K + 1 := by linarith only [hK]
  have hq : 0 < η / (K + 1) := div_pos hη hden
  let τ : ℝ≥0 := ⟨min 1 (η / (K + 1)), le_min (by norm_num) hq.le⟩
  refine ⟨τ, lt_min (by norm_num) hq, min_le_left _ _, ?_⟩
  calc
    (τ : ℝ) * K ≤ (τ : ℝ) * (K + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) τ.coe_nonneg
    _ ≤ η / (K + 1) * (K + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
    _ = η := div_mul_cancel₀ _ hden.ne'

theorem uniform_originalSquareSmooth_HaarGaussian_mixing {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hδT : δ ≤ T) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            let original := originalSquareSmoothFrameRelativeTrace Ω ε ha
              (hδ.trans_le hδt) hl r hr f
            let gaussian := rawSquareOriginalGaussianTrace Ω ε ha t r f
            Integrable original (frameAverage d) ∧ Integrable gaussian (relativeGaussian d) ∧
              ‖(∫ U, original U ∂frameAverage d) - (∫ y, gaussian y ∂relativeGaussian d)‖ ≤
                η * relativeHeatMass Ω hfinite := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  obtain ⟨KF, hKF, DF, hF⟩ := uniform_originalSmoothFrame_average_damping_replacement
    hf hc hf₀ hf₁ hf₂ ε ha hδ hδT
  obtain ⟨KG, hKG, DG, hG⟩ := uniform_rawOriginalGaussian_average_damping_replacement
    hf hc hf₀ hf₁ hf₂ ε ha hδ hT
  have hζ : 0 < η / 3 := by positivity
  obtain ⟨τ, hτ, hτ1, hsmall⟩ := exists_positive_small_damping (add_nonneg hKF hKG) hζ
  obtain ⟨DM, hM⟩ := uniform_originalUntruncatedSmooth_HaarGaussian_mixing
    hf hc hf₀ hf₁ hf₂ ε ha hδ hδ₁ hδT τ hτ hζ
  refine ⟨max 4 (max DF (max DG DM)), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hd' := (le_max_right _ _).trans hd
  have hf := hF d ((le_max_left _ _).trans hd') Ω hfinite hpos
    t hδt htT l hl hl2 r hr τ hτ hτ1
  have hg := hG d ((le_max_left _ _).trans ((le_max_right _ _).trans hd'))
    Ω hfinite hpos t hδt htT r hr τ hτ hτ1
  have hm := hM d ((le_max_right _ _).trans ((le_max_right _ _).trans hd'))
    Ω hfinite hpos t hδt htT l hl hl2 r hr
  dsimp only at hf hg hm ⊢
  have hB := relativeHeatMass_nonneg Ω hfinite hpos ((le_max_left _ _).trans hd)
  have hτKF : (τ : ℝ) * KF ≤ η / 3 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hKG) τ.coe_nonneg).trans hsmall
  have hτKG : (τ : ℝ) * KG ≤ η / 3 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hKF) τ.coe_nonneg).trans hsmall
  let A := ∫ U, originalSquareSmoothFrameRelativeTrace Ω ε ha
    (hδ.trans_le hδt) hl r hr f U ∂frameAverage d
  let B := ∫ U, originalUntruncatedSmoothFrameRelativeTrace Ω ε ha
    (hδ.trans_le hδt) hl r hr τ hτ f U ∂frameAverage d
  let C := ∫ y, rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f y ∂relativeGaussian d
  let D := ∫ y, rawSquareOriginalGaussianTrace Ω ε ha t r f y ∂relativeGaussian d
  have hAB : ‖A - B‖ ≤ (η / 3) * relativeHeatMass Ω hfinite :=
    hf.2.2.trans (mul_le_mul_of_nonneg_right hτKF hB)
  have hBC : ‖B - C‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := hm.2.2
  have hCD : ‖C - D‖ ≤ (η / 3) * relativeHeatMass Ω hfinite := by
    rw [norm_sub_rev]
    exact hg.2.2.trans (mul_le_mul_of_nonneg_right hτKG hB)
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
