module

public import HighDimensionalNeumannPolya.SharpOverlapGain
public import HighDimensionalNeumannPolya.WeightedKernelNormalization
public import Mathlib.MeasureTheory.Group.Prod

/-!
Integrating the exact overlap against the Fourier power measure of the
indicator of the domain. The change of variables applies also to more
general weights whenever the joint integral is absolutely convergent.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem integral_positionKernel_sq_weight (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    (f : Point d → Point d → ℝ)
    (hi : Integrable (fun z : Point d × Point d =>
      f z.1 z.2 * ‖positionKernel Ω z.1 z.2‖ ^ 2) (volume.prod volume)) :
    (∫ z : Point d × Point d, f z.1 z.2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 ∂volume.prod volume) =
      domainVolume (Ω : Set (Point d)) *
        ∫ v, (∫ ξ, f ξ (ξ + v)) ∂indicatorSpectrum Ω hfinite := by
  let g := fun z : Point d × Point d => f z.1 z.2 * ‖positionKernel Ω z.1 z.2‖ ^ 2
  have hi' := (measurePreserving_prod_add volume volume).integrable_comp_of_integrable hi
  have hshift (ξ : Point d) :
      (∫ η, g (ξ, η)) = ∫ v, g (ξ, ξ + v) :=
    (integral_add_left_eq_self (μ := volume) (fun η => g (ξ, η)) ξ).symm
  have hV := domainVolume_pos hpos hfinite
  rw [integral_indicatorSpectrum, mul_div_cancel₀ _ hV.ne']
  change (∫ z, g z ∂volume.prod volume) = _
  rw [integral_prod g hi]
  simp_rw [hshift]
  rw [integral_integral_swap (f := fun ξ v => g (ξ, ξ + v)) hi']
  apply integral_congr_ae
  filter_upwards [fourier_domainIndicator_positionIndicator Ω hfinite] with v hv
  rw [hv, ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only [g]
    rw [norm_positionKernel_swap Ω ξ (ξ + v)]
    simp only [positionKernel, add_sub_cancel_left]

theorem positiveShellOverlap_nonneg (v : Point d) : 0 ≤ positiveShellOverlap v :=
  integral_nonneg fun _ => mul_nonneg (positiveShell_nonneg _ _) (positiveShell_nonneg _ _)

theorem measurable_positiveShellOverlap :
    Measurable (positiveShellOverlap (d := d)) := by
  have hc : Continuous (fun z : Point d × Point d =>
      positiveShell d 0 z.2 * positiveShell d 0 (z.2 + z.1)) :=
    ((continuous_positiveShell d 0).comp continuous_snd).mul
      ((continuous_positiveShell d 0).comp (continuous_snd.add continuous_fst))
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem integral_positiveShellOverlap_loss (hd : 0 < d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) :
    normalizedHeatLoss Ω hfinite (1 / 4) * (∫ ξ, positiveShell d 0 ξ ^ 2) ≤
      (∫ ξ, positiveShell d 0 ξ ^ 2) - ∫ v, positiveShellOverlap v ∂indicatorSpectrum Ω hfinite := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  let S := ∫ ξ, positiveShell d 0 ξ ^ 2
  have hS : 0 ≤ S := integral_nonneg fun ξ => sq_nonneg _
  have hO : Integrable positiveShellOverlap (indicatorSpectrum Ω hfinite) := by
    refine (integrable_const S).mono' measurable_positiveShellOverlap.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (positiveShellOverlap_nonneg _)]
      exact (positiveShellOverlap_le hd v).trans (mul_le_of_le_one_left hS (heatSymbol_le_one _ _))
  have hH : Integrable (heatSymbol (1 / 4)) (indicatorSpectrum Ω hfinite) := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_heatSymbol _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (heatSymbol_pos _ _)]
      exact heatSymbol_le_one _ _
  have hb := integral_mono hO (hH.mul_const S) (positiveShellOverlap_le hd)
  rw [integral_mul_const] at hb
  rw [← integral_indicatorSpectrum_heatDeficit, integral_sub (integrable_const _) hH,
    integral_const, probReal_univ, one_smul, sub_mul, one_mul]
  exact sub_le_sub_left hb _

end HighDimensionalNeumannPolya
