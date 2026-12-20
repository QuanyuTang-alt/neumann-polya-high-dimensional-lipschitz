module

public import HighDimensionalNeumannPolya.TailHeatShift
public import HighDimensionalNeumannPolya.HeatSurfaceVolume

/-! Integrate over the momentum variable before the displacement.
All constants are independent of dimension and the domain. -/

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
namespace TailHeat
variable {b s r x t : ℝ}
open SharpPlane

theorem weight_le (hd : 4 ≤ d) (v : Point d) :
    Integrable (weight (momentumDirection v)) ∧
    (∫ ξ, weight (momentumDirection v) ξ) ≤ 3*scale*unitWeyl d := by
  have hi : Integrable (positiveShell d 0) :=
    (continuous_positiveShell d 0).integrable_of_hasCompactSupport
      (hasCompactSupport_positiveShell d 0)
  have hj : Integrable (fun ξ => positiveShell d 0 ξ ^ 3) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_positiveShell d 0).pow 3
    exact (hasCompactSupport_positiveShell d 0).comp_left (g:=fun y : ℝ => y^3) (zero_pow (by decide))
  have hk := direction hd (momentumDirection v)
  refine ⟨(hi.add hj).add hk.1,?_⟩
  unfold weight
  have hij : Integrable (fun ξ => positiveShell d 0 ξ + positiveShell d 0 ξ ^ 3) := hi.add hj
  rw [integral_add hij hk.1,integral_add hi hj]
  have hs : (∫ ξ, positiveShell d 0 ξ) ≤ scale*unitWeyl d := by
    simpa only [pow_one] using mass hd (k:=1) (by decide) (by decide)
  have ht := hk.2.trans (mul_le_of_le_one_right
    (mul_pos scale_pos (unitWeyl_pos (by omega))).le
    (pow_le_one₀ (norm_nonneg _) (direction_le v)))
  linarith only [hs,ht,mass hd (k:=3) (by decide) le_rfl]

variable {b : ℝ≥0}

theorem inner_error (hd : 4 ≤ d) (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) ≤ 1) (v : Point d) :
    (∫ ξ, error b ξ (ξ+v)) ≤ factor b v * (3*scale*unitWeyl d) := by
  have hw := weight_le hd v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw.2 (factor_nonneg hb v))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun ξ => mul_nonneg (positiveShell_nonneg _ _) (sq_nonneg _))
    (hw.1.const_mul _) (Eventually.of_forall fun ξ => error_shift hb hb' ξ v)

def price := 1920 * scale

theorem price_pos : 0 < price := mul_pos (by norm_num) scale_pos

theorem integral_error (hd : 4 ≤ d) (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) ≤ 1)
    (hf : volume (Ω : Set (Point d)) < ∞) (hp : 0 < volume (Ω : Set (Point d))) :
    domainVolume (Ω : Set (Point d)) *
      (∫ v, (∫ ξ, error b ξ (ξ+v)) ∂indicatorSpectrum Ω hf) ≤
      price * b * (unitWeyl d * surfaceVolume Ω hf) := by
  have hi := integrable_indicatorSpectrum_heatDeficit Ω hf hp (1/4)
  have hm : (∫ v, (∫ ξ, error b ξ (ξ+v)) ∂indicatorSpectrum Ω hf) ≤
      ∫ v, factor b v * (3*scale*unitWeyl d) ∂indicatorSpectrum Ω hf :=
    integral_mono_of_nonneg (Eventually.of_forall fun v =>
      integral_nonneg fun ξ => mul_nonneg (positiveShell_nonneg _ _) (sq_nonneg _))
      ((hi.const_mul _).mul_const _) (Eventually.of_forall (inner_error hd hb hb'))
  refine (mul_le_mul_of_nonneg_left hm (domainVolume_pos hp hf).le).trans_eq ?_
  unfold factor
  rw [integral_mul_const,integral_const_mul,integral_indicatorSpectrum_heatDeficit,
    surfaceVolume_eq Ω hf hp,price]
  ring

end TailHeat
end HighDimensionalNeumannPolya
