module

public import HighDimensionalNeumannPolya.HeatDirectionalMultiplier
public import HighDimensionalNeumannPolya.HeatSurfaceVolume

/-! Dimension-free energy bound for smoothed indicator functions. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} (f : FreeL2 d) {s : ℝ≥0} (hs : 0 < s) (ht : s ≤ 1/4)

include hs ht in
theorem heatGradient_bound :
    ∀ᵐ ξ ∂volume, ‖physicalMomentum ξ‖ ^ 2 * ‖(𝓕 (freeHeat s f)) ξ‖ ^ 2 ≤
      (s:ℝ)⁻¹ * ((1-heatSymbol (1/4) ξ) * ‖(𝓕 f) ξ‖ ^ 2) := by
  rw [fourier_freeHeat]
  filter_upwards [heatMultiplier_coeFn s (𝓕 f)] with ξ hξ
  rw [hξ,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heatSymbol_derivative_bound hs ht ξ) (sq_nonneg _)

include hs ht in
theorem heatDirection_integrable {e : Point d} (he : ‖e‖ = 1) :
    Integrable (heatDirectionFunction f s e) := by
  apply ((heatDeficit_integrable (1/4) (𝓕 f)).const_mul (s:ℝ)⁻¹).mono'
  · exact (by unfold physicalMomentum; fun_prop :
      Continuous (fun ξ => ⟪e,physicalMomentum ξ⟫_ℝ ^ 2)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 (freeHeat s f))).norm.pow 2)
  · filter_upwards [heatGradient_bound f hs ht] with ξ hξ
    rw [heatDirectionFunction,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hξ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [he,one_mul] using abs_real_inner_le_norm e (physicalMomentum ξ)) 2

include hs ht in
theorem heatDirectionEnergy_sum (b : OrthonormalBasis (Fin d) ℝ (Point d)) :
    ∑ k, heatDirectionEnergy f s (b k) ≤ (s:ℝ)⁻¹ * (‖f‖ ^ 2 - heatPairing (1/4) f) := by
  have hi (k : Fin d) (_ : k ∈ Finset.univ) := heatDirection_integrable f hs ht (b.norm_eq_one k)
  unfold heatDirectionEnergy
  rw [← integral_finsetSum _ hi,← integral_heatDeficit,← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ hi)
    ((heatDeficit_integrable (1/4) (𝓕 f)).const_mul _)
  filter_upwards [heatGradient_bound f hs ht] with ξ hξ
  rw [heatDirection_sum f s b]
  exact hξ

include hs ht in
theorem heatDirectionEnergy_translation (hi : Integrable (freeHeat s f : Point d → ℂ))
    {e : Point d} (he : ‖e‖ = 1) (t : ℝ) :
    ‖spatialTranslation (t • e) (freeHeat s f) - freeHeat s f‖ ^ 2 ≤
      t^2 * heatDirectionEnergy f s e := by
  rw [norm_spatialTranslation_sub_sq _ _ hi,heatDirectionEnergy,← integral_const_mul]
  have hb := (heatDirection_integrable f hs ht he).const_mul (t^2)
  have ha (ξ : Point d) : ‖translationPhase (t • e) ξ - 1‖ ^ 2 * ‖(𝓕 (freeHeat s f)) ξ‖ ^ 2 ≤
      t^2 * heatDirectionFunction f s e ξ := by
    rw [heatDirectionFunction,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (translationPhase_distance _ _ _) (sq_nonneg _)
  refine integral_mono (hb.mono' ?_ ?_) hb ha
  · exact ((continuous_translationPhase.comp (continuous_const.prodMk continuous_id)).sub
      continuous_const).norm.pow 2 |>.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)
  · filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact ha ξ

include hs ht in
theorem surfaceVolume_gradient (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) :
    ∑ k, heatDirectionEnergy (domainIndicator Ω hf) s (b k) ≤ (s:ℝ)⁻¹ * surfaceVolume Ω hf := by
  simpa only [norm_domainIndicator_sq,surfaceVolume] using
    heatDirectionEnergy_sum (domainIndicator Ω hf) hs ht b

end HighDimensionalNeumannPolya
