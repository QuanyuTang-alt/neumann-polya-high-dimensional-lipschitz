module

public import HighDimensionalNeumannPolya.HeatSurfaceVolume

/-! A bounded plateau function for Gaussian averages. Its two constant
parts allow a squared-error estimate on the transition region. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

def heatPlateau (a : ℝ) := min (max (4*a-1) 0) 1

theorem heatPlateau_mem (a : ℝ) : heatPlateau a ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem heatPlateau_zero {a : ℝ} (h : a ≤ 1/4) : heatPlateau a = 0 := by
  rw [heatPlateau,max_eq_right (by linarith : 4*a-1 ≤ 0),min_eq_left zero_le_one]

theorem heatPlateau_one {a : ℝ} (h : 1/2 ≤ a) : heatPlateau a = 1 :=
  min_eq_right ((show 1 ≤ 4*a-1 by linarith).trans (le_max_left _ _))

theorem heatPlateau_lipschitz (a b : ℝ) : |heatPlateau a - heatPlateau b| ≤ 4 * |a-b| := by
  unfold heatPlateau
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [show 4*a-1-(4*b-1) = 4*(a-b) by ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]

theorem heatPlateau_change {c : ℝ} (hc : c = 0 ∨ c = 1) (a b : ℝ) :
    |heatPlateau a - heatPlateau b| ≤ 16 * |a-b| * (|c-b| + |a-b|) := by
  by_cases h : 1/4 ≤ |c-b| + |a-b|
  · refine (heatPlateau_lipschitz a b).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (a-b))]
  have h₁ := abs_le.mp (show |c-b| ≤ 1/4 by linarith [abs_nonneg (a-b)])
  have h₂ := abs_le.mp (show |c-a| ≤ 1/4 by
    have ht := abs_sub_le c b a
    rw [abs_sub_comm b a] at ht
    linarith)
  have he : heatPlateau a = heatPlateau b := by
    rcases hc with he|he
    · rw [heatPlateau_zero (by linarith : a ≤ 1/4),heatPlateau_zero (by linarith : b ≤ 1/4)]
    · rw [heatPlateau_one (by linarith : 1/2 ≤ a),heatPlateau_one (by linarith : 1/2 ≤ b)]
  rw [he,sub_self,abs_zero]
  positivity

variable {d : ℕ} (Ω : Opens (Point d)) (s : ℝ≥0)

def plateauIndicator (x : Point d) : ℂ := heatPlateau (heatPositionIndicator Ω s x).re

theorem measurable_plateauIndicator : Measurable (plateauIndicator Ω s) := by
  have hm := measurable_heatPositionIndicator Ω s
  unfold plateauIndicator heatPlateau
  fun_prop

theorem norm_plateauIndicator_le_one (x : Point d) : ‖plateauIndicator Ω s x‖ ≤ 1 := by
  rw [plateauIndicator,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatPlateau_mem _).1]
  exact (heatPlateau_mem _).2

theorem plateauIndicator_distance (x : Point d) :
    ‖positionIndicator Ω x - plateauIndicator Ω s x‖ ≤ 4 * ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖ := by
  have he : positionIndicator Ω x = (realIndicator Ω x : ℂ) := by
    by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator,realIndicator,h]
  have he' : heatPlateau (realIndicator Ω x) = realIndicator Ω x := by
    by_cases h : x ∈ (Ω : Set (Point d)) <;> norm_num [realIndicator,h,heatPlateau]
  rw [he,plateauIndicator,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← heatReal_eq Ω s x,Complex.ofReal_re,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simpa only [he'] using heatPlateau_lipschitz (realIndicator Ω x) (heatPositionIndicator Ω s x).re

end HighDimensionalNeumannPolya
