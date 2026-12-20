module

public import HighDimensionalNeumannPolya.NormalizedMomentumStability

/-!
The minimum of parallel and antiparallel direction distances is
Lipschitz under perturbation of both vectors. This gives both the
stopping condition and the near-parallel bound from preceding failure.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {V : Type*} [NormedAddCommGroup V]

def projectiveDirectionSeparation (v w : V) : ℝ := min ‖v - w‖ ‖v + w‖

theorem projectiveDirectionSeparation_nonneg (v w : V) :
    0 ≤ projectiveDirectionSeparation v w :=
  le_min (norm_nonneg _) (norm_nonneg _)

theorem projectiveDirectionSeparation_perturb_le (v w v' w' : V) :
    projectiveDirectionSeparation v w ≤ projectiveDirectionSeparation v' w' +
      ‖v - v'‖ + ‖w - w'‖ := by
  have hm : ‖v - w‖ ≤ ‖v' - w'‖ + ‖v - v'‖ + ‖w - w'‖ := by
    have he : v - w = (v' - w') + (v - v') - (w - w') := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hp : ‖v + w‖ ≤ ‖v' + w'‖ + ‖v - v'‖ + ‖w - w'‖ := by
    have he : v + w = (v' + w') + (v - v') + (w - w') := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  unfold projectiveDirectionSeparation
  rcases le_total ‖v' - w'‖ ‖v' + w'‖ with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hm
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hp

theorem abs_projectiveDirectionSeparation_sub_le (v w v' w' : V) :
    |projectiveDirectionSeparation v w - projectiveDirectionSeparation v' w'| ≤
      ‖v - v'‖ + ‖w - w'‖ := by
  have h₁ := projectiveDirectionSeparation_perturb_le v w v' w'
  have h₂ := projectiveDirectionSeparation_perturb_le v' w' v w
  rw [norm_sub_rev v' v, norm_sub_rev w' w] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem projectiveDirectionSeparation_le_two {v w : V} (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) : projectiveDirectionSeparation v w ≤ 2 :=
  (min_le_right _ _).trans ((norm_add_le _ _).trans (by linarith))

theorem projectiveDirectionSeparation_le_of_previous_failure
    {v w v' w' : V} {θ : ℝ} (hθ : 0 < θ)
    (hf : projectiveDirectionSeparation v' w' < 2 * θ)
    (hv : ‖v - v'‖ ≤ θ / 100) (hw : ‖w - w'‖ ≤ θ / 100) :
    projectiveDirectionSeparation v w ≤ 4 * θ := by
  have hb := projectiveDirectionSeparation_perturb_le v w v' w'
  linarith

end HighDimensionalNeumannPolya
