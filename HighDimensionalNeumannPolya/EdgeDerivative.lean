module

public import HighDimensionalNeumannPolya.SquareRootEdge
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
A genuine uniform derivative bound for the explicit smooth cutoff.
The constant is selected from the derivative of mathlib's fixed smooth
transition, not supplied as an additional hypothesis.
-/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped Topology

namespace HighDimensionalNeumannPolya.FrozenTrial

theorem deriv_smoothTransition_zero_left {u : ℝ} (hu : u < 0) :
    deriv Real.smoothTransition u = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_lt_nhds hu] with z hz
    exact Real.smoothTransition.zero_of_nonpos hz.le
  rw [h.deriv_eq, deriv_const]

theorem deriv_smoothTransition_zero_right {u : ℝ} (hu : 1 < u) :
    deriv Real.smoothTransition u = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_gt_nhds hu] with z hz
    exact Real.smoothTransition.one_of_one_le hz.le
  rw [h.deriv_eq, deriv_const]

theorem exists_smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ‖deriv Real.smoothTransition u‖ ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u => ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · exact (hC u hu).trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition u = 0 := by
      by_cases hu0 : u < 0
      · exact deriv_smoothTransition_zero_left hu0
      · exact deriv_smoothTransition_zero_right
          (lt_of_not_ge fun hu1 => hu ⟨le_of_not_gt hu0, hu1⟩)
    rw [hzero, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)

def transitionDerivativeBound : ℝ := Classical.choose exists_smoothTransition_deriv_bound

theorem transitionDerivativeBound_pos : 0 < transitionDerivativeBound :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).1

theorem norm_deriv_smoothTransition_le (u : ℝ) :
    ‖deriv Real.smoothTransition u‖ ≤ transitionDerivativeBound :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).2 u

def edgeDerivativeConstant : ℝ := 1 + 2 * transitionDerivativeBound

theorem one_le_edgeDerivativeConstant : 1 ≤ edgeDerivativeConstant := by
  unfold edgeDerivativeConstant
  linarith only [transitionDerivativeBound_pos]

theorem cutoffRoot_hasDerivAt {a x : ℝ} (hx : 0 < x) :
    HasDerivAt (cutoffRoot a)
      ((1 / (2 * Real.sqrt x)) * Real.smoothTransition (2 * x / a - 1) +
        Real.sqrt x * (deriv Real.smoothTransition (2 * x / a - 1) * (2 / a))) x := by
  have hu : HasDerivAt (fun z : ℝ => 2 * z / a - 1) (2 / a) x := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id x).const_mul 2).div_const a).sub_const 1
  exact (Real.hasDerivAt_sqrt hx.ne').mul
    (((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by norm_num) _).hasDerivAt.comp x hu)

theorem norm_deriv_cutoffRoot_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ‖deriv (cutoffRoot a) x‖ ≤ edgeDerivativeConstant / Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 := Real.sq_sqrt hx.le
  have hC : 0 < transitionDerivativeBound := transitionDerivativeBound_pos
  by_cases hxa : x ≤ a
  · rw [(cutoffRoot_hasDerivAt hx).deriv]
    have hfirst :
        ‖(1 / (2 * Real.sqrt x)) * Real.smoothTransition (2 * x / a - 1)‖ ≤
          1 / (2 * Real.sqrt x) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (Real.smoothTransition.nonneg _))]
      exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
    have hsecond :
        ‖Real.sqrt x * (deriv Real.smoothTransition (2 * x / a - 1) * (2 / a))‖ ≤
          2 * transitionDerivativeBound / Real.sqrt x := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos hs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 / a)]
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_deriv_smoothTransition_le (2 * x / a - 1))
          (show 0 ≤ 2 / a by positivity)) hs.le
      rw [Real.norm_eq_abs] at h
      calc
        _ ≤ Real.sqrt x * (transitionDerivativeBound * (2 / a)) := h
        _ = (2 * transitionDerivativeBound / Real.sqrt x) * (x / a) := by
          field_simp
          nlinarith only [hs2,
            congrArg (fun z : ℝ => z * transitionDerivativeBound) hs2]
        _ ≤ 2 * transitionDerivativeBound / Real.sqrt x :=
          mul_le_of_le_one_right (by positivity) ((div_le_one ha).mpr hxa)
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 / (2 * Real.sqrt x) + 2 * transitionDerivativeBound / Real.sqrt x :=
        add_le_add hfirst hsecond
      _ ≤ edgeDerivativeConstant / Real.sqrt x := by
        unfold edgeDerivativeConstant
        have h : (0 : ℝ) ≤ (1 / 2) / Real.sqrt x := by positivity
        have heq : edgeDerivativeConstant / Real.sqrt x -
            (1 / (2 * Real.sqrt x) + 2 * transitionDerivativeBound / Real.sqrt x) =
            (1 / 2) / Real.sqrt x := by
          unfold edgeDerivativeConstant
          ring
        unfold edgeDerivativeConstant at heq
        linarith only [h, heq]
  · have h : cutoffRoot a =ᶠ[𝓝 x] Real.sqrt := by
      filter_upwards [eventually_gt_nhds (lt_of_not_ge hxa)] with y hy
      exact cutoffRoot_eq_sqrt ha hy.le
    rw [h.deriv_eq, (Real.hasDerivAt_sqrt hx.ne').deriv,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt x))]
    have hhalf : (1 / 2 : ℝ) ≤ edgeDerivativeConstant :=
      (by norm_num : (1 / 2 : ℝ) ≤ 1).trans one_le_edgeDerivativeConstant
    exact (show 1 / (2 * Real.sqrt x) = (1 / 2 : ℝ) / Real.sqrt x by ring).le.trans
      (div_le_div_of_nonneg_right hhalf hs.le)

end HighDimensionalNeumannPolya.FrozenTrial
