module

public import HighDimensionalNeumannPolya.TruncatedMoment

/-! A bounded moment with derivative supported away from the origin. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def cappedMoment (q T y : ℝ) := truncatedMoment q y - truncatedMoment T y

variable {q T : ℝ}

theorem cappedMoment_smooth (q T : ℝ) : ContDiff ℝ ∞ (cappedMoment q T) :=
  (truncatedMoment_smooth q).sub (truncatedMoment_smooth T)

theorem deriv_cappedMoment (q T : ℝ) :
    deriv (cappedMoment q T) = fun y => momentSlope q y - momentSlope T y :=
  funext fun y => ((truncatedMoment_hasDerivAt q y).sub (truncatedMoment_hasDerivAt T y)).deriv

theorem cappedMoment_zero_nhds (hq : 0 < q) (hT : 0 < T) :
    ∀ᶠ x in 𝓝 0, cappedMoment q T x = 0 := by
  filter_upwards [truncatedMoment_zero_nhds hq, truncatedMoment_zero_nhds hT] with x hx hx'
  rw [cappedMoment, hx, hx', sub_zero]

theorem momentSlope_antitone (hq : 0 < q) (h : q ≤ T) {y : ℝ} (hy : 0 ≤ y) :
    momentSlope T y ≤ momentSlope q y :=
  Real.smoothTransition.monotone (sub_le_sub
    (div_le_div_of_nonneg_left hy (by positivity) (pow_le_pow_left₀ hq.le h 2)) le_rfl)

theorem deriv_cappedMoment_mem (hq : 0 < q) (h : q ≤ T) (y : ℝ) :
    deriv (cappedMoment q T) y ∈ Icc (0 : ℝ) 1 := by
  simp only [deriv_cappedMoment]
  rcases le_total 0 y with hy|hy
  · exact ⟨sub_nonneg.mpr (momentSlope_antitone hq h hy),
      sub_le_self _ (momentSlope_nonneg _ _) |>.trans (momentSlope_le _ _)⟩
  · rw [momentSlope_zero hq (hy.trans (by positivity)),
      momentSlope_zero (hq.trans_le h) (hy.trans (by positivity))]
    simp

theorem support_deriv_cappedMoment (hq : 0 < q) (h : q ≤ T) :
    Function.support (deriv (cappedMoment q T)) ⊆ Icc (2*q^2) (3*T^2) := by
  intro y hy
  simp only [Function.mem_support, deriv_cappedMoment] at hy
  have hh := pow_le_pow_left₀ hq.le h 2
  constructor
  · by_contra! he
    rw [momentSlope_zero hq he.le, momentSlope_zero (hq.trans_le h) (by linarith), sub_zero] at hy
    exact hy rfl
  · by_contra! he
    rw [momentSlope_one hq (by linarith), momentSlope_one (hq.trans_le h) he.le, sub_self] at hy
    exact hy rfl

theorem hasCompactSupport_deriv_cappedMoment (hq : 0 < q) (h : q ≤ T) :
    HasCompactSupport (deriv (cappedMoment q T)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_deriv_cappedMoment hq h)

end HighDimensionalNeumannPolya
