module

public import HighDimensionalNeumannPolya.TailRadialMask

/-! The volume of a thin strip of the energy shell is linear in
its width. A larger fixed shell pays a fixed exponential factor. -/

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
open SharpPlane

def strip (δ : ℝ) := (Ioo 0 δ).indicator (fun _ => (1:ℝ))

theorem strip_mask (δ : ℝ) : Mask (strip δ) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo,
    fun _ => indicator_nonneg (fun _ _ => zero_le_one) _,?_⟩
  intro x
  by_cases h : x ∈ Ioo 0 δ
  · rw [strip,indicator_of_mem h]
    exact (le_add_of_nonneg_right h.1.le).trans (outer_pos h.1)
  rw [strip,indicator_of_notMem h]
  exact outer_nonneg _

theorem strip_mass (hd : 4 ≤ d) (hδ : 0 < δ) :
    (∫ ξ, strip δ (shellX d 0 ξ)) ≤ δ * unitWeyl d := by
  have hp : 2 ≤ (d:ℝ)/2 := by
    have h : (4:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  apply (div_le_iff₀ (unitWeyl_pos (d:=d) (by omega))).mp
  rw [unitWeyl,integral_shellX_normalized (by omega : 0 < d)]
  have hi : Integrable (strip δ) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const measure_Ioo_lt_top.ne)
  have he : (∫ x, strip δ x) = δ := by
    rw [strip,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul,mul_one,
      Real.volume_real_Ioo_of_le hδ.le,sub_zero]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (radialDensity_nonneg (by linarith) x) ((strip_mask δ).nonneg x)) hi ?_).trans_eq he
  exact Eventually.of_forall fun x => by
    dsimp only
    by_cases h : x ∈ Ioo 0 δ
    · rw [strip,indicator_of_mem h,mul_one]
      refine (radialDensity_le_exp hp le_rfl h.1.le).trans ?_
      rw [Real.exp_zero,one_mul]
      exact Real.exp_le_one_iff.mpr (by linarith [h.1])
    simp only [strip,indicator_of_notMem h,mul_zero,le_refl]

def size (T : ℝ) := scale * Real.exp T

theorem size_pos (T : ℝ) : 0 < size T := mul_pos scale_pos (Real.exp_pos _)

theorem outer_mass (hd : 4 ≤ d) (hT : 0 ≤ T) :
    (∫ ξ, outer (shellX d T ξ)) ≤ size T * unitWeyl d := by
  apply (div_le_iff₀ (unitWeyl_pos (d:=d) (by omega))).mp
  simpa only [neg_zero,zero_div,Real.exp_zero,mul_one,size,scale,unitWeyl,
    outer,positiveShellProfile] using! normalized_shellTailMoment_le hd hT (s:=0) le_rfl 3

def lane (f : ℝ → ℝ) (e ξ : Point d) :=
  (1 + ⟪physicalMomentum ξ,e⟫_ℝ^2) * f (shellX d 0 ξ)

theorem Mask.lane_mass {f : ℝ → ℝ} (h : Mask f) (hd : 0 < d) (v : Point d) :
    Integrable (lane f (momentumDirection v)) ∧
    (∫ ξ, lane f (momentumDirection v) ξ) ≤ 2 * ∫ ξ, f (shellX d 0 ξ) := by
  unfold lane
  have hi := h.int d 0
  rcases (momentumLength_nonneg v).eq_or_lt with he|he
  · simp only [momentumDirection,← he,inv_zero,zero_smul,inner_zero_right,
      zero_pow (by decide : 2 ≠ 0),add_zero,one_mul]
    exact ⟨hi,le_mul_of_one_le_left (integral_nonneg fun _ => h.nonneg _) (by norm_num)⟩
  have he' := norm_momentumDirection he
  have hj := h.unit_int 0 _ he'
  simp only [add_mul,one_mul]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,two_mul]
  exact add_le_add le_rfl (h.unit_le hd (by positivity) _ he')

end TailComm
end HighDimensionalNeumannPolya
