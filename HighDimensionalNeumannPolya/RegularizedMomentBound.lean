module

public import HighDimensionalNeumannPolya.RegularizedMoment

/-! A quantitative estimate with a single constant for the whole family
of positive root regularizations, in the normalization of Section 15. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology ContDiff

namespace HighDimensionalNeumannPolya

open FrozenTrial

def momentHeatBound (M : ℝ) :=
  max 0 (smoothTraceHeatConstant 1 1 (compactTestFourierBound M) edgeDerivativeConstant)

theorem momentHeatBound_nonneg (M : ℝ) : 0 ≤ momentHeatBound M := le_max_left _ _

def momentHeatConstant : ℝ :=
  |smoothTraceHeatConstant 1 1 (compactTestFourierBound 0) edgeDerivativeConstant| +
  |smoothTraceHeatConstant 1 1 (compactTestFourierBound 1) edgeDerivativeConstant -
    smoothTraceHeatConstant 1 1 (compactTestFourierBound 0) edgeDerivativeConstant|

theorem momentHeatConstant_nonneg : 0 ≤ momentHeatConstant :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem momentHeatBound_le {M : ℝ} (hM : 0 ≤ M) :
    momentHeatBound M ≤ momentHeatConstant * (1 + M) := by
  let S := fun r => smoothTraceHeatConstant 1 1 (compactTestFourierBound r) edgeDerivativeConstant
  have hS : S M = S 0 + (S 1 - S 0)*M := by
    dsimp only [S, smoothTraceHeatConstant, compactTestFourierBound]
    ring
  refine max_le (mul_nonneg momentHeatConstant_nonneg (by positivity)) ?_
  rw [mul_add, mul_one]
  refine hS.le.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hM))
  · exact (le_abs_self (S 0)).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem smoothTraceHeatConstant_moment {M η I : ℝ} (hη : 0 ≤ η)
    (hi : I ≤ compactTestFourierBound M * η) :
    smoothTraceHeatConstant η η I edgeDerivativeConstant ≤ momentHeatBound M * η := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)
  have hc := shellBlockPerturbationHeatConstant_nonneg edgeDerivativeConstant
  unfold smoothTraceHeatConstant
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hi (by norm_num : (0 : ℝ) ≤ 2)) (by positivity))) ?_
  exact le_of_eq (by ring)

namespace NormalizedDomain

variable {f : ℝ → ℝ} {M η a : ℝ}

theorem regularized_window_le (X : NormalizedDomain) (hd : 4 ≤ X.d) (ha : 0 < a)
    (hM : 0 ≤ M) (hη : 0 ≤ η) (h : SmoothMomentWindow f M η) :
    |X.regularized ha f| ≤ momentHeatBound M * η * X.B := by
  let F := complexifiedRealTest f
  have hf := contDiff_complexifiedRealTest h.smooth
  have hc := hasCompactSupport_deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp
    h.smooth).1 h.compact
  have hf₀ : F 0 = 0 := by simp only [F, complexifiedRealTest, h.at_zero, Complex.ofReal_zero]
  have hf' : deriv F 0 = 0 := by
    rw [deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp h.smooth).1]
    simp only [complexifiedRealTest, h.deriv_zero, Complex.ofReal_zero]
  let b : ℝ≥0 := ⟨η, hη⟩
  have hb (y : ℝ) : ‖deriv F y‖ ≤ b := by
    change ‖deriv (complexifiedRealTest f) y‖ ≤ η
    simpa only [iteratedDeriv_one] using h.complex_bound 1 le_rfl (by decide) y
  have hh := (shellSmoothRelativeTrace_heat_le_of_bounds hf hc hf₀ hf' b b hb
    h.complex_lipschitz X.d hd X.Ω.domain X.Ω.volume_lt_top X.Ω.volume_pos _ _
    (regularizedRoot_edgeBounds ha) (cutoffRoot_continuous a).measurable
    (regularizedRoot_abs_le_sqrt a) 0 le_rfl zero_le_one).2
  rw [shellSmoothRelativeTrace_eq_singleNumerator X.Ω.domain X.Ω.volume_lt_top X.Ω.volume_pos hd
    hf hc hf₀ hf' (regularizedRoot_edgeBounds ha) (cutoffRoot_continuous a).measurable
    (regularizedRoot_abs_le_sqrt a) le_rfl zero_le_one, smoothTestFourierWeight_norm_integral] at hh
  simp_rw [edgeProfile_cutoffM] at hh
  rw [X.regularized_eq, rawUntruncatedSquareNumerator_eq X.Ω.domain X.Ω.volume_lt_top ha]
  refine (Complex.abs_re_le_norm _).trans (hh.trans ?_)
  rw [← X.B_eq]
  exact mul_le_mul_of_nonneg_right (smoothTraceHeatConstant_moment hη (h.fourier hM)) X.B_pos.le

end NormalizedDomain

end HighDimensionalNeumannPolya
