module

public import HighDimensionalNeumannPolya.DyadicTubeCount

/-!
Two applications of the same tube estimate. With one endpoint fixed,
the other lies close to its line. With both momenta fixed and separated
in one coordinate, it is the translation which lies close to a line.
-/

@[expose] public noncomputable section
open NormedSpace

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {x y z a : EuclideanSpace ℝ ι}
  {θ M L g : ℝ}

theorem projectiveDirectionSeparation_comm (x y : EuclideanSpace ℝ ι) :
    projectiveDirectionSeparation x y = projectiveDirectionSeparation y x := by
  rw [projectiveDirectionSeparation, projectiveDirectionSeparation, norm_sub_rev x y, add_comm x y]

theorem projective_partner_tube (hθ : 0 ≤ θ) (hz : ‖z + a‖ ≤ L)
    (h : projectiveDirectionSeparation (normalize (y+a)) (normalize (z+a)) ≤ θ) :
    InGridTube (-a) (normalize (y+a)) z L (L*θ) := by
  have hb := mul_le_mul_of_nonneg_right hz hθ
  rw [projectiveDirectionSeparation_comm, projectiveDirectionSeparation] at h
  rcases min_le_iff.mp h with h|h
  · refine ⟨‖z+a‖, by rwa [abs_of_nonneg (norm_nonneg _)], ?_⟩
    have he := mul_le_mul_of_nonneg_left h (norm_nonneg (z+a))
    have h1 : ‖‖z+a‖ • (normalize (z+a) - normalize (y+a))‖ ≤ L*θ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact he.trans hb
    rw [smul_sub, norm_smul_normalize] at h1
    exact (congrArg norm (by abel : z - (-a + ‖z+a‖ • normalize (y+a)) =
      z+a - ‖z+a‖ • normalize (y+a))).le.trans h1
  · refine ⟨-‖z+a‖, by rwa [abs_neg, abs_of_nonneg (norm_nonneg _)], ?_⟩
    have h1 : ‖‖z+a‖ • (normalize (z+a) + normalize (y+a))‖ ≤ L*θ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans hb
    rw [smul_add, norm_smul_normalize] at h1
    rw [neg_smul]
    exact (congrArg norm (by abel : z - (-a + -(‖z+a‖ • normalize (y+a))) =
      z+a + ‖z+a‖ • normalize (y+a))).le.trans h1

theorem coord_wedge_le (i : ι) (hx : ‖x‖ ≤ 1) (y : EuclideanSpace ℝ ι) :
    ‖x i • y - y i • x‖ ≤ 2 * projectiveDirectionSeparation x y := by
  have aux (v : EuclideanSpace ℝ ι) :
      ‖x i • v - v i • x‖ ≤ 2 * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, two_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x i).trans hx)
        (norm_nonneg v)).trans_eq (one_mul _))
      ((mul_le_mul (PiLp.norm_apply_le v i) hx (norm_nonneg x) (norm_nonneg v)).trans_eq
        (mul_one _))
  unfold projectiveDirectionSeparation
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · rw [min_eq_left h, norm_sub_rev x y]
    have he := aux (y-x)
    rw [PiLp.sub_apply, smul_sub, sub_smul] at he
    simpa only [sub_sub_sub_cancel_right] using he
  · rw [min_eq_right h, add_comm x y]
    have he := aux (y+x)
    rw [PiLp.add_apply, smul_add, add_smul, add_sub_add_right_eq_sub] at he
    exact he

theorem coord_wedge_normalized (i : ι)
    (h : projectiveDirectionSeparation (normalize x) (normalize y) ≤ θ) :
    ‖x i • y - y i • x‖ ≤ ‖x‖ * ‖y‖ * (2*θ) := by
  have h1 := (coord_wedge_le i (norm_normalize_le_one x) (normalize y)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))
  have he : x i • y - y i • x = (‖x‖ * ‖y‖) •
      (normalize x i • normalize y - normalize y i • normalize x) := by
    have hx : ‖x‖ * normalize x i = x i := congrArg (fun v : EuclideanSpace ℝ ι => v i)
      (norm_smul_normalize x)
    have hy : ‖y‖ * normalize y i = y i := congrArg (fun v : EuclideanSpace ℝ ι => v i)
      (norm_smul_normalize y)
    rw [smul_sub, smul_smul, smul_smul, mul_right_comm, hx, mul_assoc _ ‖y‖, hy,
      mul_smul, norm_smul_normalize, mul_comm ‖x‖, mul_smul, norm_smul_normalize]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem projective_parameter_tube (i : ι) (hg : 0 < g) (hw : g ≤ |(y-z) i|)
    (hL : ‖y+a‖ ≤ L) (hM : ‖y-z‖ ≤ M)
    (h : projectiveDirectionSeparation (normalize (y+a)) (normalize (z+a)) ≤ θ) :
    InGridTube (-y) (normalize (y-z)) a (L*M/g) (‖y+a‖ * ‖z+a‖ * (2*θ) / g) := by
  let t := (y+a) i / (y-z) i
  have hp := hg.trans_le hw
  have ht : |t| ≤ L/g := by
    rw [show t = _ from rfl, abs_div]
    refine div_le_div₀ ((norm_nonneg _).trans hL) ?_ hg hw
    exact (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (y+a) i).trans hL)
  refine ⟨t * ‖y-z‖, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (norm_nonneg _), mul_div_right_comm]
    exact mul_le_mul ht hM (norm_nonneg _) ((abs_nonneg t).trans ht)
  rw [mul_smul, norm_smul_normalize]
  have he : (y-z) i • (a - (-y + t • (y-z))) =
      (y+a) i • (z+a) - (z+a) i • (y+a) := by
    have ht' : (y-z) i * t = (y+a) i := mul_div_cancel₀ _ (abs_pos.mp hp)
    rw [smul_sub, smul_add, smul_smul, ht', PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply]
    simp only [smul_neg, sub_smul, add_smul, smul_sub, smul_add]
    abel
  rw [le_div_iff₀ hg, mul_comm]
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [← Real.norm_eq_abs, ← norm_smul, he]
  exact coord_wedge_normalized i h

end HighDimensionalNeumannPolya
