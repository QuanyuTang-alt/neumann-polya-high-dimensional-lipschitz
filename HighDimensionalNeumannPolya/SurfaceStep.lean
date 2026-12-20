module

public import HighDimensionalNeumannPolya.SurfaceBandEnergy

/-! A step function of the truncated indicator has small L¹ cost.
Its gradient is confined to the region of large truncation error. -/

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
open FrozenTrial

def step := intervalStep (1/4) (3/4) ∘ realPart Ω hf

theorem smooth : ContDiff ℝ ∞ (step Ω hf) :=
  (intervalStep_smooth _ _).comp (real_smooth Ω hf)

theorem mem (x : Point d) : step Ω hf x ∈ Icc (0:ℝ) 1 :=
  intervalStep_mem _ _ _

theorem binary (x : Point d) :
    ‖(step Ω hf x : ℂ) - positionIndicator Ω x‖ ≤ 1 := by
  have hm := mem Ω hf x
  by_cases hx : x ∈ (Ω : Set (Point d))
  · rw [positionIndicator,indicator_of_mem hx,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hm.1,hm.2]
  rw [positionIndicator,indicator_of_notMem hx,sub_zero,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hm.1]
  exact hm.2

theorem agreement (x : Point d) (h : 16 * err Ω hf x < 1) :
    (step Ω hf x : ℂ) = positionIndicator Ω x ∧ _root_.gradient (step Ω hf) x = 0 := by
  have h₁ : ‖positionIndicator Ω x - u Ω hf x‖ < 1/4 := by
    unfold err at h
    nlinarith only [h]
  have h₂ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h₁)
  rw [Complex.sub_re] at h₂
  by_cases hx : x ∈ (Ω : Set (Point d))
  · rw [positionIndicator,indicator_of_mem hx,Complex.one_re] at h₂
    have hh : step Ω hf x = 1 := intervalStep_one (by norm_num)
      (show 3/4 ≤ (u Ω hf x).re by linarith only [h₂.2])
    exact ⟨by rw [hh,Complex.ofReal_one,positionIndicator,indicator_of_mem hx],
      gradient_zero_on_upper_plateau (fun y => (mem Ω hf y).2) hh⟩
  rw [positionIndicator,indicator_of_notMem hx,Complex.zero_re] at h₂
  have hh : step Ω hf x = 0 := intervalStep_zero (by norm_num)
    (show (u Ω hf x).re ≤ 1/4 by linarith only [h₂.1])
  exact ⟨by rw [hh,Complex.ofReal_zero,positionIndicator,indicator_of_notMem hx],
    gradient_zero_on_lower_plateau (fun y => (mem Ω hf y).1) hh⟩

theorem distance (x : Point d) :
    ‖(step Ω hf x : ℂ) - positionIndicator Ω x‖ ≤ 16 * err Ω hf x := by
  by_cases h : 16 * err Ω hf x < 1
  · rw [(agreement Ω hf x h).1,sub_self,norm_zero,err]
    positivity
  exact (binary Ω hf x).trans (le_of_not_gt h)

def C : ℝ≥0 := ⟨transitionDerivativeBound,transitionDerivativeBound_pos.le⟩ *
  ‖((3/4:ℝ)-1/4)⁻¹‖₊

theorem grad_le (x : Point d) :
    ‖_root_.gradient (step Ω hf) x‖ ≤ C * ‖_root_.gradient (realPart Ω hf) x‖ := by
  rw [norm_gradient_eq_fderiv,norm_gradient_eq_fderiv,step,
    fderiv_comp x ((intervalStep_smooth _ _).differentiable (by norm_num) _)
      ((real_smooth Ω hf).differentiable (by norm_num) x)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (intervalStep_lipschitz _ _))
      (norm_nonneg _))

theorem grad_sq (x : Point d) :
    ‖_root_.gradient (step Ω hf) x‖^2 ≤ (C:ℝ)^2 * energy Ω hf x := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (grad_le Ω hf x) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (gradient_real_le Ω hf x) (sq_nonneg _)

theorem grad_one (x : Point d) :
    ‖_root_.gradient (step Ω hf) x‖ ≤ (C:ℝ)^2 * energy Ω hf x + 16 * err Ω hf x := by
  have he : 0 ≤ err Ω hf x := sq_nonneg _
  have hg := grad_sq Ω hf x
  by_cases h : 16 * err Ω hf x < 1
  · rw [(agreement Ω hf x h).2,norm_zero]
    nlinarith only [he,hg,sq_nonneg ‖_root_.gradient (step Ω hf) x‖]
  nlinarith only [h,hg,sq_nonneg (1-‖_root_.gradient (step Ω hf) x‖)]

end SurfaceBand
end HighDimensionalNeumannPolya
