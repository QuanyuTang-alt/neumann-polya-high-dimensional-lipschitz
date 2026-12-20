module

public import HighDimensionalNeumannPolya.RegularizedMoment

/-! Uniform convergence as the root cutoff decreases, with the exact
fixed test used in the last step of the paper. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open FrozenTrial

variable {q T : ℝ}

theorem cappedMoment_eq_zero (hq : 0 < q) (h : q ≤ T) {y : ℝ} (hy : y ≤ q^2) :
    cappedMoment q T y = 0 := by
  have hh := pow_le_pow_left₀ hq.le h 2
  rw [cappedMoment, truncatedMoment_zero hq (by nlinarith),
    truncatedMoment_zero (hq.trans_le h) (by nlinarith), sub_zero]

theorem cappedMoment_rawShellValue (hq : 0 < q) (h : q ≤ T) {a : ℝ} (ha : 0 < a)
    (haq : a ≤ q) {d : ℕ} (ξ : Point d) :
    cappedMoment q T (rawShellValue d a ξ) = cappedMoment q T (positiveShell d 0 ξ ^ 2) := by
  unfold rawShellValue positiveShell
  rcases le_total a (shellX d 0 ξ) with hx|hx
  · rw [cutoffM_eq_sq ha hx, max_eq_left (ha.le.trans hx)]
  · have hsq := pow_le_pow_left₀ (le_max_right (shellX d 0 ξ) 0)
      (max_le (hx.trans haq) hq.le) 2
    rw [cappedMoment_eq_zero hq h ((FrozenTrial.cutoffM_le_positive_sq ha _).trans hsq),
      cappedMoment_eq_zero hq h hsq]

namespace NormalizedDomain

theorem regularized_capped_limit (hq : 0 < q) (h : q ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : NormalizedDomain), 4 ≤ X.d →
      ∀ (a : ℝ) (ha : 0 < a), a < δ →
        |X.regularized ha (cappedMoment q T) - X.relative (cappedMoment q T)| ≤ ε * X.B := by
  have hf := cappedMoment_smooth q T
  have hc := hasCompactSupport_deriv_cappedMoment hq h
  have hf₀ : complexifiedRealTest (cappedMoment q T) 0 = 0 := by
    simp [complexifiedRealTest, cappedMoment_eq_zero hq h (sq_nonneg q)]
  have hz (y : ℝ) (hy : y ≤ q^2) : deriv (complexifiedRealTest (cappedMoment q T)) y = 0 := by
    rw [deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp hf).1, complexifiedRealTest]
    have hh := pow_le_pow_left₀ hq.le h 2
    simp only [deriv_cappedMoment, momentSlope_zero hq (by nlinarith : y ≤ 2*q^2),
      momentSlope_zero (hq.trans_le h) (by nlinarith : y ≤ 2*T^2), sub_zero, Complex.ofReal_zero]
  obtain ⟨δ, hδ, he⟩ := singleNumerator_smooth_trace_uniform_relative_convergence
    (contDiff_complexifiedRealTest hf)
    (hasCompactSupport_deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp hf).1 hc)
    hf₀ (sq_pos_of_pos hq) hz ε hε
  refine ⟨min δ q, lt_min hδ hq, ?_⟩
  intro X hd a ha had
  have hmain := he X.d hd X.Ω.domain X.Ω.volume_lt_top X.Ω.volume_pos
    0 le_rfl zero_le_one a ha (lt_min_iff.mp had).1
  simp only [regularized, relative, sharpRelative, rawUntruncatedSquareNumerator_eq
    X.Ω.domain X.Ω.volume_lt_top ha, cappedMoment_rawShellValue hq h ha
    (lt_min_iff.mp had).2.le, LipschitzDomain.vol, sub_sub_sub_cancel_right,
    ← Complex.sub_re, X.B_eq]
  exact (Complex.abs_re_le_norm _).trans hmain

end NormalizedDomain

end HighDimensionalNeumannPolya
