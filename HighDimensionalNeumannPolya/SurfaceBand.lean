module

public import HighDimensionalNeumannPolya.WholeSpaceFourierTrial
public import HighDimensionalNeumannPolya.TailHeatShift
public import HighDimensionalNeumannPolya.HeatSurfaceVolume

/-! Cut the indicator to physical momenta at most two. Heat loss
controls both the discarded mass and the retained first moment
of kinetic energy, with absolute constants. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
open scoped ContDiff FourierTransform
namespace SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < (∞:ℝ≥0∞))

def rad : ℝ≥0 := ⟨2 / (2*Real.pi),by positivity⟩

def coeff := (frequencyProjection rad (𝓕 (domainIndicator Ω hf))).val

theorem supp : HasFrequencySupport rad (coeff Ω hf) :=
  frequencySpace_hasSupport _

def u := 𝓕⁻ (coeff Ω hf : Point d → ℂ)

theorem u_smooth : ContDiff ℝ ∞ (u Ω hf) := contDiff_inverseFourier (supp Ω hf)

theorem u_ae : (𝓕⁻ (coeff Ω hf) : FreeL2 d) =ᵐ[volume] u Ω hf :=
  inverseFourierL2_ae_eq_integral _ (frequency_integrable (supp Ω hf))

theorem ball (ξ : Point d) : ξ ∈ Metric.closedBall 0 (rad:ℝ) ↔ momentumLength ξ ≤ 2 := by
  rw [Metric.mem_closedBall,dist_zero_right,momentumLength,mul_comm]
  exact le_div_iff₀ (by positivity : 0 < 2 * Real.pi)

theorem discount (ξ : Point d) :
    min (momentumLength ξ ^ 2) 1 ≤ 8 * (1-heatSymbol (1/4) ξ) := by
  rw [heatSymbol_eq_momentumLength]
  push_cast
  exact TailHeat.deficit _

theorem budget :
    ∀ᵐ ξ ∂volume, ‖(𝓕 (domainIndicator Ω hf)) ξ - coeff Ω hf ξ‖^2 +
      ‖physicalMomentum ξ‖^2 * ‖coeff Ω hf ξ‖^2 ≤
        32 * ((1-heatSymbol (1/4) ξ) * ‖(𝓕 (domainIndicator Ω hf)) ξ‖^2) := by
  filter_upwards [frequencyProjection_coeFn rad (𝓕 (domainIndicator Ω hf))] with ξ hξ
  rw [coeff,hξ,norm_physicalMomentum_eq_length]
  have h := discount ξ
  by_cases hball : ξ ∈ Metric.closedBall 0 (rad:ℝ)
  · rw [indicator_of_mem hball,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hl := (ball ξ).mp hball
    rcases le_total (momentumLength ξ ^ 2) 1 with hx|hx
    · rw [min_eq_left hx] at h
      linarith only [h,sq_nonneg (momentumLength ξ)]
    rw [min_eq_right hx] at h
    nlinarith only [h,hl,momentumLength_nonneg ξ]
  rw [indicator_of_notMem hball,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,← mul_assoc]
  have hl := lt_of_not_ge (mt (ball ξ).mpr hball)
  rw [min_eq_right (by nlinarith : 1 ≤ momentumLength ξ ^ 2)] at h
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [h])

theorem total :
    (∫ ξ, 32 * ((1-heatSymbol (1/4) ξ) * ‖(𝓕 (domainIndicator Ω hf)) ξ‖^2)) =
      32 * surfaceVolume Ω hf := by
  rw [integral_const_mul,integral_heatDeficit,norm_domainIndicator_sq,surfaceVolume]

theorem kinetic :
    (∫ ξ, ‖physicalMomentum ξ‖ ^ 2 * ‖coeff Ω hf ξ‖ ^ 2) ≤
      32 * surfaceVolume Ω hf := by
  rw [← total]
  apply integral_mono_of_nonneg (Eventually.of_forall fun ξ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((heatDeficit_integrable _ _).const_mul _)
  filter_upwards [budget Ω hf] with ξ h
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

def err (x : Point d) := ‖positionIndicator Ω x - u Ω hf x‖ ^ 2

theorem err_int : Integrable (err Ω hf) ∧ (∫ x, err Ω hf x) ≤ 32 * surfaceVolume Ω hf := by
  let f := domainIndicator Ω hf
  let v := (𝓕⁻ (coeff Ω hf) : FreeL2 d)
  have he : (fun x => ‖(f-v) x‖^2) =ᵐ[volume] err Ω hf := by
    filter_upwards [Lp.coeFn_sub f v,domainIndicator_eq_positionIndicator Ω hf,u_ae Ω hf]
      with x h h₁ h₂
    rw [h,Pi.sub_apply,err]
    unfold f v
    rw [h₁,h₂]
  refine ⟨(integrable_norm_sq _).congr he,?_⟩
  rw [← integral_congr_ae he,integral_norm_sq,← Lp.norm_fourier_eq,fourier_sub,show v = (𝓕⁻ (coeff Ω hf) : FreeL2 d) from rfl,
    fourier_fourierInv_eq,← integral_norm_sq,← total]
  apply integral_mono_ae (integrable_norm_sq _) ((heatDeficit_integrable _ _).const_mul _)
  filter_upwards [budget Ω hf,Lp.coeFn_sub (𝓕 f) (coeff Ω hf)] with ξ h he'
  rw [he',Pi.sub_apply]
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans h

end SurfaceBand
end HighDimensionalNeumannPolya
