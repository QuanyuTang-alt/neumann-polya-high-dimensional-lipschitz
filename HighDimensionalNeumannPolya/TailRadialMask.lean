module

public import HighDimensionalNeumannPolya.SharpPlaneMoment
public import HighDimensionalNeumannPolya.TailHeatShift

/-! Moment estimates for radial masks. The constants remain uniform
for the thin edge of the positive shell. -/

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
namespace TailComm
variable {T δ M : ℝ}

def outer (x : ℝ) := positiveShellProfile 0 3 x

theorem outer_nonneg (x : ℝ) : 0 ≤ outer x := positiveShellProfile_nonneg _ _ _

theorem outer_pos {x : ℝ} (hx : 0 < x) : 1 + x ≤ outer x := by
  rw [outer,positiveShellProfile,indicator_of_mem hx,sub_zero]
  simpa only [pow_one] using pow_le_pow_right₀
    (show 1 ≤ 1+x by linarith) (by decide : 1 ≤ 3)

theorem outer_zero {x : ℝ} (hx : x ≤ 0) : outer x = 0 :=
  by rw [outer,positiveShellProfile,indicator_of_notMem (not_lt.mpr hx)]

structure Mask (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ outer x

theorem outer_mask : Mask outer :=
  ⟨measurable_positiveShellProfile _ _,outer_nonneg,fun _ => le_rfl⟩

namespace Mask
variable {f : ℝ → ℝ} (h : Mask f)
include h

theorem int (d : ℕ) (T : ℝ) : Integrable (fun ξ => f (shellX d T ξ)) := by
  apply (integrable_positiveShellProfile (t:=T) (s:=0) le_rfl 3).mono'
    (h.meas.comp (continuous_shellX d T).measurable).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (h.nonneg _)]
    exact h.le _

theorem energy (d : ℕ) (T : ℝ) :
    Integrable (fun ξ => ‖physicalMomentum ξ‖ ^ 2 * f (shellX d T ξ)) := by
  apply (integrable_physicalShellProfile (t:=T) (s:=0) le_rfl 3).mono'
  · exact (((by unfold physicalMomentum; fun_prop : Continuous fun ξ : Point d =>
      ‖physicalMomentum ξ‖ ^ 2).measurable).mul
      (h.meas.comp (continuous_shellX d T).measurable)).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (h.nonneg _))]
    exact mul_le_mul_of_nonneg_left (h.le _) (sq_nonneg _)

theorem unit_int (T : ℝ) (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ => ⟪physicalMomentum ξ,e⟫_ℝ ^ 2 * f (shellX d T ξ)) := by
  apply (integrable_shell_directionalProfile (t:=T) (s:=0) le_rfl 3 e he).mono'
  · exact (((by unfold physicalMomentum; fun_prop : Continuous fun ξ : Point d =>
      ⟪physicalMomentum ξ,e⟫_ℝ ^ 2).measurable).mul
      (h.meas.comp (continuous_shellX d T).measurable)).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (h.nonneg _))]
    exact mul_le_mul_of_nonneg_left (h.le _) (sq_nonneg _)

theorem unit_le (hd : 0 < d) (hT : T ≤ (d:ℝ)/2) (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ, ⟪physicalMomentum ξ,e⟫_ℝ ^ 2 * f (shellX d T ξ)) ≤ ∫ ξ, f (shellX d T ξ) := by
  rw [integral_shell_directionalMoment hd T h.meas (h.energy d T) e he,
    div_le_iff₀ (by positivity : 0 < (d:ℝ)),mul_comm,← integral_const_mul]
  apply integral_mono (h.energy d T) ((h.int d T).const_mul _)
  intro ξ
  by_cases hx : 0 < shellX d T ξ
  · apply mul_le_mul_of_nonneg_right _ (h.nonneg _)
    unfold shellX at hx
    linarith only [hT,hx]
  have hz : f (shellX d T ξ) = 0 := le_antisymm
    ((h.le _).trans_eq (outer_zero (le_of_not_gt hx))) (h.nonneg _)
  simp [hz]

end Mask

end TailComm
end HighDimensionalNeumannPolya
