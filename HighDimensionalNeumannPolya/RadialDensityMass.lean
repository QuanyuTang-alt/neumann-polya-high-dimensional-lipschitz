module

public import HighDimensionalNeumannPolya.GridSourceSpectra

/-! Plancherel and the heat deficit separately for bounded integrable
densities and for the indicator. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

theorem radialDensity_bound {a : ℝ} (ha : 0 < a) (n : ℕ)
    (q : BoundedSymbol (Point d)) (hi : Integrable q.symbol) :
    (∫ v, radialMoment a n v * ‖𝓕 q.symbol v‖^2) ≤
      displacementGaussianConstant a n * ((q.bound:ℝ) * (∫ x, ‖q.symbol x‖)) := by
  obtain ⟨hf,he⟩ := integrableDensity_fourier_sq_mass q hi
  have hh := integral_mono (radialMoment_integrable ha n hf)
    (hf.const_mul (displacementGaussianConstant a n)) (fun x => mul_le_mul_of_nonneg_right
      (momentum_pow_scaledGaussian_le_constant ha n x) (sq_nonneg _))
  rw [integral_const_mul,he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (displacementGaussianConstant_pos _ _).le)
  rw [← integral_const_mul]
  have hb (x : Point d) : ‖q.symbol x‖^2 ≤ (q.bound:ℝ) * ‖q.symbol x‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (q.norm_le x) (norm_nonneg _)
  have ht := hi.norm.const_mul (q.bound:ℝ)
  exact integral_mono (ht.mono' (hi.norm.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hb x)) ht hb

namespace GridSource
variable (C : GridSource d) {a : ℝ} {n : ℕ}

theorem radial_indicator (hp : 0 < volume (C.Ω : Set (Point d))) (ha : 0 < a) (hn : 1 ≤ n) :
    (∫ v, radialMoment a n v * ‖𝓕 C.χ v‖^2) ≤ displacementGaussianHeatConstant a n * C.S := by
  have h := integral_momentum_pow_scaledGaussian_heat_le C.Ω C.fin hp ha hn
  rw [integral_indicatorSpectrum,div_le_iff₀ (domainVolume_pos hp C.fin)] at h
  rw [S,surfaceVolume_eq _ _ hp]
  refine le_trans ?_ (h.trans_eq (by ring))
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [fourier_domainIndicator_positionIndicator C.Ω C.fin] with v hv
  rw [hv]
  rfl

def principalConstant (L a : ℝ) (n : ℕ) :=
  2 * (displacementGaussianHeatConstant a n + displacementGaussianConstant a n * sourceConstant L)

theorem radial_main (hp : 0 < volume (C.Ω : Set (Point d))) (ha : 0 < a) (hn : 1 ≤ n) :
    (∫ v, radialMoment a n v * C.mainSpectrum v) ≤ principalConstant C.L a n * C.S := by
  have herr : (∫ x, ‖C.err x‖) ≤ C.price := by
    rw [C.err_eq]
    simp only [Pi.sub_apply]
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) C.S_nonneg)).trans
      C.error_le
  have hf := radialDensity_bound ha n (spatialCutoffErrorSymbol C.cut) C.int_err
  change (∫ v, radialMoment a n v * ‖𝓕 C.err v‖^2) ≤
    displacementGaussianConstant a n * ((1:ℝ) * (∫ x, ‖C.err x‖)) at hf
  rw [one_mul] at hf
  have hl := hf.trans (mul_le_mul_of_nonneg_left herr (displacementGaussianConstant_pos _ _).le)
  have hi : Integrable (fun v => ‖𝓕 C.err v‖^2) := (integrableDensity_fourier_sq_mass (spatialCutoffErrorSymbol C.cut) C.int_err).1
  simp_rw [mainSpectrum,mul_left_comm (radialMoment a n _) 2,mul_add (radialMoment a n _)]
  rw [integral_const_mul,integral_add (radialMoment_integrable ha n C.int_χ_sq)
    (radialMoment_integrable ha n hi)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (C.radial_indicator hp ha hn) hl)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by unfold principalConstant price; ring)

end GridSource
end HighDimensionalNeumannPolya
