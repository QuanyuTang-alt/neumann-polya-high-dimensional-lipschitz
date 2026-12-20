module

public import HighDimensionalNeumannPolya.SharpPlaneMoment
public import HighDimensionalNeumannPolya.HeatDirectionalMultiplier
public import HighDimensionalNeumannPolya.FrequencyPlane

/-! Momentum vectors representing point evaluation after the sharp
multiplier. The displacement bound uses an isotropic second moment. -/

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
namespace SharpPlane
open scoped FourierTransform

def rad (d : ℕ) : ℝ≥0 := ⟨shellSupportRadius d 0,(shellSupportRadius_pos d 0).le⟩

def plane (y : Point d) := sharpK d (frequencyPlane (rad d) y).val

theorem root_out {ξ : Point d} (h : ξ ∉ Metric.closedBall 0 (rad d : ℝ)) :
    (sharpRootSymbol d).symbol ξ = 0 := by
  have hx : shellX d 0 ξ ≤ 0 :=
    le_of_not_gt (fun hξ => h (shellX_pos_mem_closedBall d 0 ξ hξ))
  simp only [sharpRootSymbol,shellProfileSymbol,Real.sqrt_eq_zero_of_nonpos hx,Complex.ofReal_zero]

theorem coeff (y : Point d) :
    plane y =ᵐ[volume] fun ξ => (sharpRootSymbol d).symbol ξ * forwardPhase ξ y := by
  filter_upwards [(sharpRootSymbol d).operator_coeFn volume (frequencyPlane (rad d) y).val,
    frequencyPlane_coeFn (rad d) y] with ξ hs hp
  rw [plane,sharpK,hs,hp]
  by_cases h : ξ ∈ Metric.closedBall 0 (rad d : ℝ)
  · rw [indicator_of_mem h]
  rw [root_out h,zero_mul,zero_mul]

theorem support (f : FreeL2 d) : HasFrequencySupport (rad d) (sharpK d f) := by
  filter_upwards [(sharpRootSymbol d).operator_coeFn volume f] with ξ hs hξ
  have h : ξ ∉ Metric.closedBall 0 (rad d : ℝ) := by
    simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hξ
  rw [sharpK,hs,root_out h,zero_mul]

theorem eval (y : Point d) (f : FreeL2 d) :
    ⟪plane y,f⟫_ℂ = 𝓕⁻ (sharpK d f : Point d → ℂ) y := by
  refine ((sharpK_selfAdjoint d).isSymmetric (frequencyPlane (rad d) y).val f).trans ?_
  exact inner_frequencyPlane (rad d) y ⟨sharpK d f,support f⟩

theorem plane_sq (y : Point d) : ‖plane y‖ ^ 2 = ∫ ξ, positiveShell d 0 ξ := by
  rw [← integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [coeff y] with ξ h
  rw [h,norm_mul,norm_forwardPhase,mul_one,root_sq]

theorem plane_le (hd : 4 ≤ d) (y : Point d) :
    ‖plane y‖ ^ 2 ≤ scale * unitWeyl d := by
  rw [plane_sq]
  simpa only [pow_one] using mass hd (k:=1) (by decide) (by decide)

theorem phase (ξ y z : Point d) :
    ‖forwardPhase ξ y - forwardPhase ξ z‖ ^ 2 ≤ |⟪physicalMomentum ξ,y-z⟫_ℝ| ^ 2 := by
  have he : forwardPhase ξ (y-z) = translationPhase (-(y-z)) ξ := by
    rw [translationPhase,inner_neg_left,real_inner_comm,forwardPhase]
  have hz : forwardPhase ξ (z-z) = 1 := by
    simp [forwardPhase]
  have h := translationPhase_distance (-(y-z)) ξ 1
  rw [one_smul,one_pow,one_mul,inner_neg_left,neg_sq,real_inner_comm] at h
  rw [sq_abs,← one_mul ‖_ - _‖,← Circle.norm_coe (Real.fourierChar ⟪ξ,z⟫_ℝ),
    ← norm_mul,mul_sub,inversePhase_mul_forwardPhase,inversePhase_mul_forwardPhase,hz,he]
  exact h

theorem plane_diff (hd : 4 ≤ d) (y z : Point d) :
    ‖plane y - plane z‖ ^ 2 ≤ scale * unitWeyl d * ‖y-z‖ ^ 2 := by
  rw [← integral_norm_sq]
  have hi := direction hd (y-z)
  refine (integral_mono_ae (integrable_norm_sq _) hi.1 ?_).trans hi.2
  filter_upwards [coeff y,coeff z,Lp.coeFn_sub (plane y) (plane z)] with ξ hy hz h
  rw [h,Pi.sub_apply,hy,hz,← mul_sub,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (phase ξ y z) (sq_nonneg _)

end SharpPlane
end HighDimensionalNeumannPolya
