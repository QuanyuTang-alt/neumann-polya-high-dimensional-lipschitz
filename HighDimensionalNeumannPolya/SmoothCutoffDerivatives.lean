module

public import HighDimensionalNeumannPolya.EdgeDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
Global derivative bounds for the literal smooth scalar cutoffs.
The constants are obtained from their compact transition intervals;
the square-root tail is handled with its actual derivative.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped NNReal Topology

namespace HighDimensionalNeumannPolya.FrozenTrial

theorem smoothTransition_lipschitz :
    LipschitzWith ⟨transitionDerivativeBound, transitionDerivativeBound_pos.le⟩
      Real.smoothTransition :=
  lipschitzWith_of_nnNorm_deriv_le
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by norm_num))
    (fun x => norm_deriv_smoothTransition_le x)

theorem cutoffRoot_deriv_zero {a x : ℝ} (ha : 0 < a) (hx : x < a / 2) :
    deriv (cutoffRoot a) x = 0 := by
  have h : cutoffRoot a =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact cutoffRoot_zero ha hy.le
  rw [h.deriv_eq, deriv_const]

theorem cutoffRoot_deriv_eq_sqrt {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    deriv (cutoffRoot a) x = 1 / (2 * Real.sqrt x) := by
  have h : cutoffRoot a =ᶠ[𝓝 x] Real.sqrt := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact cutoffRoot_eq_sqrt ha hy.le
  rw [h.deriv_eq, (Real.hasDerivAt_sqrt (ha.trans hx).ne').deriv]

theorem exists_cutoffRoot_deriv_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ x : ℝ, ‖deriv (cutoffRoot a) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (a / 4) (2 * a))).bddAbove_image
    ((cutoffRoot_contDiff ha).continuous_deriv (by norm_num)).norm.continuousOn
  refine ⟨⟨max (max C 0) (1 / (2 * Real.sqrt a)), by
    exact (le_max_right C 0).trans (le_max_left _ _)⟩, ?_⟩
  intro x
  by_cases hx : x < a / 4
  · rw [cutoffRoot_deriv_zero ha (show x < a / 2 by linarith only [hx, ha]), norm_zero]
    exact (le_max_right C 0).trans (le_max_left _ _)
  by_cases hx1 : 2 * a < x
  · rw [cutoffRoot_deriv_eq_sqrt ha (show a < x by linarith only [hx1, ha]),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hx1, ha]))
        (by norm_num))).trans (le_max_right _ _)
  exact ((hC (mem_image_of_mem _ ⟨le_of_not_gt hx, le_of_not_gt hx1⟩)).trans
    (le_max_left C 0)).trans (le_max_left _ _)

def rootDerivativeBound (a : ℝ) (ha : 0 < a) : ℝ≥0 :=
  Classical.choose (exists_cutoffRoot_deriv_bound ha)

theorem cutoffRoot_deriv_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖deriv (cutoffRoot a) x‖ ≤ rootDerivativeBound a ha :=
  Classical.choose_spec (exists_cutoffRoot_deriv_bound ha) x

theorem cutoffRoot_lipschitz {a : ℝ} (ha : 0 < a) :
    LipschitzWith (rootDerivativeBound a ha) (cutoffRoot a) :=
  lipschitzWith_of_nnNorm_deriv_le
    ((cutoffRoot_contDiff ha).differentiable (by norm_num))
    (fun x => cutoffRoot_deriv_le ha x)

theorem centralCutoff_deriv_le (u : ℝ) :
    ‖deriv centralCutoff u‖ ≤ 4 * (transitionDerivativeBound : ℝ) := by
  have h := (hasDerivAt_const u (1 : ℝ)).sub
    (((Real.smoothTransition.contDiff (n := ⊤)).differentiable
      (by norm_num) (4 * u - 1)).hasDerivAt.comp u
      (((hasDerivAt_id u).const_mul 4).sub_const 1))
  change HasDerivAt centralCutoff _ u at h
  rw [h.deriv]
  simp only [mul_one, zero_sub, norm_neg, norm_mul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_right (norm_deriv_smoothTransition_le _) (by norm_num)).trans_eq
    (by ring)

end HighDimensionalNeumannPolya.FrozenTrial
