module

public import HighDimensionalNeumannPolya.PositionCommutator
public import HighDimensionalNeumannPolya.WeightedEdgeConvergence
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
The manuscript's actual weighted position-kernel square integral is
exactly volume times the Weyl factor times the indicator-spectrum
scalar integral. Translation, Tonelli and Fourier identification
account for both variables and the normalization.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def weightedPositionKernelSq (Ω : Opens (Point d)) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    ((1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N) *
      (f (shellX d t ξ) - f (shellX d t η)) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2)

theorem fourier_domainIndicator_positionIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    (𝓕 (domainIndicator Ω hfinite) : FreeL2 d) =ᵐ[volume] 𝓕 (positionIndicator Ω) := by
  refine (fourierL2_ae_eq_integral _ (integrable_domainIndicator Ω hfinite)).trans ?_
  exact Filter.Eventually.of_forall fun v =>
    Real.fourier_congr_ae (domainIndicator_eq_positionIndicator Ω hfinite) v

theorem norm_positionKernel_swap (Ω : Opens (Point d)) (ξ η : Point d) :
    ‖positionKernel Ω ξ η‖ = ‖positionKernel Ω η ξ‖ := by
  rw [← conj_positionKernel, Complex.norm_conj]

theorem measurable_weightedEdgeDifference_joint {f : ℝ → ℝ} (hf : Measurable f)
    (N : ℕ) (t : ℝ) :
    Measurable (fun z : Point d × Point d => weightedEdgeDifference f N t z.2 z.1) := by
  have h₁ : Continuous (fun z : Point d × Point d => shellX d t z.1) :=
    (continuous_shellX d t).comp continuous_fst
  have h₂ : Continuous (fun z : Point d × Point d => shellX d t (z.1 + z.2)) :=
    (continuous_shellX d t).comp (continuous_fst.add continuous_snd)
  unfold weightedEdgeDifference
  exact (((measurable_const.add (h₁.measurable.max measurable_const)).add
    (h₂.measurable.max measurable_const)).pow_const (2 * N)).mul
    (((hf.comp h₁.measurable).sub (hf.comp h₂.measurable)).pow_const 2)

theorem weightedPositionKernelSq_eq_displacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {f : ℝ → ℝ} (hf : Measurable f)
    (N : ℕ) (t : ℝ) :
    weightedPositionKernelSq Ω f N t =
      ∫⁻ v : Point d, ∫⁻ ξ : Point d, ENNReal.ofReal
        (weightedEdgeDifference f N t v ξ * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
  unfold weightedPositionKernelSq
  have hshift (ξ : Point d) :
      (∫⁻ η : Point d, ENNReal.ofReal
        ((1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N) *
          (f (shellX d t ξ) - f (shellX d t η)) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2)) =
        ∫⁻ v : Point d, ENNReal.ofReal
          (weightedEdgeDifference f N t v ξ * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    rw [← lintegral_add_left_eq_self (μ := volume) (fun η : Point d => ENNReal.ofReal
      ((1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N) *
        (f (shellX d t ξ) - f (shellX d t η)) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2)) ξ]
    apply lintegral_congr
    intro v
    rw [norm_positionKernel_swap Ω ξ (ξ + v)]
    simp only [positionKernel, add_sub_cancel_left]
    rfl
  simp_rw [hshift]
  apply lintegral_lintegral_swap
  have hF : Continuous (𝓕 (positionIndicator Ω)) :=
    continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)
  exact (ENNReal.measurable_ofReal.comp
    ((measurable_weightedEdgeDifference_joint hf N t).mul
      ((hF.measurable.comp measurable_snd).norm.pow_const 2))).aemeasurable

theorem weightedPositionKernelSq_eq_scalar (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    weightedPositionKernelSq Ω f N t =
      ENNReal.ofReal (domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        (∫ v, weightedEdgeIntegral f N t v ∂indicatorSpectrum Ω hfinite)) := by
  let W := weyl d 1 ((d : ℝ) / 2)
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hW : 0 < W := weyl_pos d (by norm_num) hp
  have hV := domainVolume_pos hpos hfinite
  rw [weightedPositionKernelSq_eq_displacement Ω hfinite hf N t]
  have hinner (v : Point d) :
      (∫⁻ ξ : Point d, ENNReal.ofReal
        (weightedEdgeDifference f N t v ξ * ‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =
        ENNReal.ofReal W * ENNReal.ofReal (weightedEdgeIntegral f N t v) *
          ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_mul (weightedEdgeDifference_nonneg f N t v _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_weightedEdgeDifference_all h hf N t v)
        (Filter.Eventually.of_forall fun ξ => weightedEdgeDifference_nonneg f N t v ξ)]
    have hi : (∫ ξ : Point d, weightedEdgeDifference f N t v ξ) =
        W * weightedEdgeIntegral f N t v := by
      unfold weightedEdgeIntegral
      exact (mul_div_cancel₀ _ hW.ne').symm
    rw [hi, ENNReal.ofReal_mul hW.le]
  simp_rw [hinner]
  have hpoint : (fun v : Point d => ENNReal.ofReal W *
      ENNReal.ofReal (weightedEdgeIntegral f N t v) *
      ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =ᵐ[volume]
      fun v => ENNReal.ofReal W * ENNReal.ofReal
        (weightedEdgeIntegral f N t v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    filter_upwards [fourier_domainIndicator_positionIndicator Ω hfinite] with v hv
    rw [hv, ENNReal.ofReal_mul (weightedEdgeIntegral_nonneg f N t v), mul_assoc]
  rw [lintegral_congr_ae hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hi : Integrable (fun v : Point d =>
      weightedEdgeIntegral f N t v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    apply (integrable_norm_sq (𝓕 (domainIndicator Ω hfinite))).bdd_mul
      (measurable_weightedEdgeIntegral hf N t).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedEdgeIntegral_nonneg f N t v)]
      exact normalized_weightedEdgeDifference_size_le h hf hd ht N v
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun v => mul_nonneg
      (weightedEdgeIntegral_nonneg f N t v) (sq_nonneg _))]
  rw [integral_indicatorSpectrum]
  have he : W * (∫ v : Point d,
      weightedEdgeIntegral f N t v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) =
      domainVolume (Ω : Set (Point d)) * W *
        ((∫ v : Point d,
          weightedEdgeIntegral f N t v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) /
            domainVolume (Ω : Set (Point d))) := by
    field_simp
  rw [← ENNReal.ofReal_mul hW.le]
  exact congrArg ENNReal.ofReal he

end HighDimensionalNeumannPolya
