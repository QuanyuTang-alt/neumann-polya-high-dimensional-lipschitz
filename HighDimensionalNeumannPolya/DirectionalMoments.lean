module

public import HighDimensionalNeumannPolya.FrameHighMoments
public import HighDimensionalNeumannPolya.EdgeMomentum

/-! Gaussian moments of a displacement in a moving frame. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def radialMoment (a : ℝ) (n : ℕ) (x : Point d) :=
  momentumLength x ^ (2*n) * Real.exp (-a * momentumLength x ^ 2)

def axisMoment (a : ℝ) (n : ℕ) (i : Fin d) (x : Point d) :=
  |physicalMomentum x i| ^ (2*n) * Real.exp (-a * momentumLength x ^ 2)

def movingMoment (F : Point d → ℝ) (a : ℝ) (n : ℕ) (i : Fin d) (U : OrthogonalFrame d) :=
  ∫ x, axisMoment a n i (frameIsometry U x) * F x

variable {a : ℝ} {F : Point d → ℝ} {n : ℕ}

theorem radialMoment_nonneg (a : ℝ) (n : ℕ) (x : Point d) :
    0 ≤ radialMoment a n x := mul_nonneg (pow_nonneg (momentumLength_nonneg _) _) (Real.exp_pos _).le

theorem axisMoment_nonneg (a : ℝ) (n : ℕ) (i : Fin d) (x : Point d) :
    0 ≤ axisMoment a n i x := by unfold axisMoment; positivity

theorem axisMoment_continuous (a : ℝ) (n : ℕ) (i : Fin d) : Continuous (axisMoment a n i) :=
  ((show Continuous (fun x : Point d => physicalMomentum x i) by
    unfold physicalMomentum; fun_prop).abs.pow _).mul
      (continuous_const.mul (continuous_momentumLength.pow 2)).rexp

theorem axisMoment_le (a : ℝ) (n : ℕ) (i : Fin d) (U : OrthogonalFrame d) (x : Point d) :
    axisMoment a n i (frameIsometry U x) ≤ radialMoment a n x := by
  have h : |physicalMomentum (frameIsometry U x) i| ≤ momentumLength x := by
    rw [← Real.norm_eq_abs,← norm_physicalMomentum_eq_length]
    have ht := PiLp.norm_apply_le (physicalMomentum (frameIsometry U x)) i
    simpa only [norm_physicalMomentum,(frameIsometry U).norm_map] using ht
  have he : momentumLength (frameIsometry U x) = momentumLength x := by
    rw [momentumLength,(frameIsometry U).norm_map,momentumLength]
  rw [axisMoment,radialMoment,he]
  gcongr

theorem radialMoment_integrable (ha : 0 < a) (n : ℕ) (hi : Integrable F) :
    Integrable (fun x => radialMoment a n x * F x) := by
  refine (hi.norm.const_mul (displacementGaussianConstant a n)).mono' ?_ ?_
  · exact ((continuous_momentumLength.pow _).mul
      (continuous_const.mul (continuous_momentumLength.pow 2)).rexp).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (radialMoment_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (momentum_pow_scaledGaussian_le_constant ha n x) (norm_nonneg _)

theorem movingMoment_joint (ha : 0 < a) (n : ℕ) (hi : Integrable F) (i : Fin d) :
    Integrable (fun z : OrthogonalFrame d × Point d =>
      axisMoment a n i (frameIsometry z.1 z.2) * F z.2) ((frameAverage d).prod volume) := by
  refine ((radialMoment_integrable ha n hi).norm.comp_snd (frameAverage d)).mono' ?_ ?_
  · exact ((axisMoment_continuous a n i).comp
      (continuous_fst.subtype_val.clm_apply continuous_snd)).aestronglyMeasurable.mul
        (hi.comp_snd _).aestronglyMeasurable
  filter_upwards with z
  change _ ≤ ‖radialMoment a n z.2 * F z.2‖
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs (radialMoment a n z.2),abs_of_nonneg (axisMoment_nonneg _ _ _ _),
    abs_of_nonneg (radialMoment_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (axisMoment_le _ _ _ _ _) (norm_nonneg _)

end HighDimensionalNeumannPolya
