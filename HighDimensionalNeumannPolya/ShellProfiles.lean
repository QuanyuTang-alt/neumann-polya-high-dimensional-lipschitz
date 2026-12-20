module

public import HighDimensionalNeumannPolya.RadialMoments

/-!
Measurable, genuinely integrable shell profiles. Their compact frequency
support justifies subsequent comparisons of Euclidean integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

def positiveShellProfile (s : ℝ) (N : ℕ) : ℝ → ℝ :=
  (Ioi s).indicator (fun x => (1 + x - s) ^ N)

theorem measurable_positiveShellProfile (s : ℝ) (N : ℕ) :
    Measurable (positiveShellProfile s N) :=
  (by fun_prop : Continuous fun x : ℝ => (1 + x - s) ^ N).measurable.indicator
    measurableSet_Ioi

theorem positiveShellProfile_nonneg (s : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ positiveShellProfile s N x := by
  apply indicator_nonneg
  intro y hy
  change s < y at hy
  exact pow_nonneg (by linarith only [hy]) N

theorem continuous_shellX (d : ℕ) (t : ℝ) : Continuous (shellX d t) := by
  unfold shellX ComplexNeumann.physicalMomentum
  fun_prop

theorem shellX_le (d : ℕ) (t : ℝ) (ξ : Point d) :
    shellX d t ξ ≤ (d : ℝ) / 2 + t := by
  unfold shellX
  exact sub_le_self _ (sq_nonneg _)

def shellSupportRadius (d : ℕ) (t : ℝ) : ℝ :=
  (|(d : ℝ) / 2 + t| + 1) / (2 * Real.pi)

theorem shellSupportRadius_pos (d : ℕ) (t : ℝ) :
    0 < shellSupportRadius d t := by
  unfold shellSupportRadius
  positivity

theorem shellX_pos_mem_closedBall (d : ℕ) (t : ℝ) (ξ : Point d)
    (hx : 0 < shellX d t ξ) :
    ξ ∈ Metric.closedBall 0 (shellSupportRadius d t) := by
  have hnorm : ‖ComplexNeumann.physicalMomentum ξ‖ < |(d : ℝ) / 2 + t| + 1 := by
    unfold shellX at hx
    nlinarith only [hx, le_abs_self ((d : ℝ) / 2 + t),
      abs_nonneg ((d : ℝ) / 2 + t), norm_nonneg (ComplexNeumann.physicalMomentum ξ),
      sq_nonneg (|(d : ℝ) / 2 + t|)]
  rw [ComplexNeumann.norm_physicalMomentum] at hnorm
  rw [Metric.mem_closedBall, dist_zero_right, shellSupportRadius,
    le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
  exact (mul_comm ‖ξ‖ (2 * Real.pi)).le.trans hnorm.le

theorem positiveShellProfile_le_bound {d : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (N : ℕ) (ξ : Point d) :
    positiveShellProfile s N (shellX d t ξ) ≤ (1 + |(d : ℝ) / 2 + t|) ^ N := by
  by_cases hx : s < shellX d t ξ
  · rw [positiveShellProfile, indicator_of_mem hx]
    apply pow_le_pow_left₀ (by linarith only [hx])
    have h := shellX_le d t ξ
    linarith only [h, hs, le_abs_self ((d : ℝ) / 2 + t)]
  · rw [positiveShellProfile, indicator_of_notMem hx]
    positivity

theorem integrable_positiveShellProfile {d : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (N : ℕ) :
    Integrable (fun ξ : Point d => positiveShellProfile s N (shellX d t ξ)) := by
  let K : Set (Point d) := Metric.closedBall 0 (shellSupportRadius d t)
  have hK : MeasurableSet K := measurableSet_closedBall
  have hi : Integrable (K.indicator (fun _ => (1 + |(d : ℝ) / 2 + t|) ^ N)) :=
    (integrable_indicator_iff hK).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  apply hi.mono'
  · exact ((measurable_positiveShellProfile s N).comp
      (continuous_shellX d t).measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (positiveShellProfile_nonneg s N _)]
      by_cases hx : s < shellX d t ξ
      · have hξ : ξ ∈ K := shellX_pos_mem_closedBall d t ξ (hs.trans_lt hx)
        rw [indicator_of_mem hξ]
        exact positiveShellProfile_le_bound hs N ξ
      · rw [positiveShellProfile, indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ => by positivity) ξ

end HighDimensionalNeumannPolya
