module

public import HighDimensionalNeumannPolya.DyadicAngularStopping

/-!
Failure at the previous angular refinement forces actual directions to
be parallel or antiparallel within `4θ`, on the doubled selected parameter
cell. The smaller endpoint also retains its radial upper bound.
-/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

theorem norm_normalize_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) : ‖NormedSpace.normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (NormedSpace.norm_normalize hx).le

theorem enlarged_dyadic_parameter_displacement {c : ℝ} (hc : 0 < c)
    {p k : ℕ} {a a' : EuclideanSpace ℝ ι}
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (p + k) a)
      (c * dyadicScale (p + k))) :
    ‖a' - a‖ ≤ (3 / 2) * (Real.sqrt (Fintype.card ι) * c) *
      dyadicScale (p + k) := by
  have h₁ := own_dyadicGridCenter_error hc (p + k) a
  have h₂ := closedCoordinateCell_norm_sub_le
    (mul_pos hc (dyadicScale_pos (p + k))).le ha'
  have he : a' - a = (a' - ownDyadicGridCenter c (p + k) a) -
      (a - ownDyadicGridCenter c (p + k) a) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

theorem enlarged_finer_parameter_displacement_le_parent {c : ℝ} (hc : 0 < c)
    {n p k : ℕ} (hnp : n ≤ p) {a a' : EuclideanSpace ℝ ι}
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (p + (k + 1)) a)
      (c * dyadicScale (p + (k + 1)))) :
    ‖a' - a‖ ≤ Real.sqrt (Fintype.card ι) * c *
      (dyadicScale n * dyadicScale k) := by
  have hb := enlarged_dyadic_parameter_displacement hc ha'
  have hscale := dyadicScale_antitone (Nat.add_le_add_right hnp k)
  have hs := mul_le_mul_of_nonneg_left hscale
    (mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) hc.le)
  rw [← Nat.add_assoc, dyadicScale_succ] at hb
  rw [← dyadicScale_add_eq_mul]
  have hpos := mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) hc.le)
      (dyadicScale_pos (p + k)).le
  nlinarith only [hb, hs, hpos]

theorem refinedGridMomentumCenter_stability_of_parameter_error {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n p k : ℕ} (hnp : n ≤ p) {y a a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a)
    (hδ : ‖a' - a‖ ≤ Real.sqrt (Fintype.card ι) * c *
      (dyadicScale n * dyadicScale k)) :
    98 * dyadicScale n / 100 ≤ ‖y + a'‖ ∧
      ‖NormedSpace.normalize (y + a') -
        NormedSpace.normalize (refinedGridMomentumCenter c n p k y a)‖ ≤
          dyadicScale k / 1000 := by
  apply enlargedMomentumCell_stability (dyadicScale_pos n) (dyadicScale_pos k)
    (dyadicScale_le_one k) (refinedGridMomentumCenter_radial_lower hc hsmall hnp hn)
  have hb := refinedGridMomentumCenter_error hc n p k hnp y a
  have he : y + a' - refinedGridMomentumCenter c n p k y a =
      (y + a - refinedGridMomentumCenter c n p k y a) + (a' - a) := by abel
  have hs := mul_le_mul_of_nonneg_right hsmall
    (mul_pos (dyadicScale_pos n) (dyadicScale_pos k)).le
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hb hδ).trans (by nlinarith only [hs]))

theorem pairGridStopsAt_actual_near_succ {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n m k : ℕ} {y z a a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hk : pairGridStopsAt c n m (k + 1) y z a)
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (max n m + (k + 1)) a)
      (c * dyadicScale (max n m + (k + 1)))) :
    projectiveDirectionSeparation (NormedSpace.normalize (y + a'))
      (NormedSpace.normalize (z + a')) ≤ 4 * dyadicScale (k + 1) := by
  have h₁ := refinedGridMomentumCenter_stability_of_parameter_error hc hsmall
    (le_max_left n m) hn
      (enlarged_finer_parameter_displacement_le_parent hc (le_max_left n m) ha')
  have h₂ := refinedGridMomentumCenter_stability_of_parameter_error hc hsmall
    (le_max_right n m) hm
      (enlarged_finer_parameter_displacement_le_parent hc (le_max_right n m) ha')
  have hb := projectiveDirectionSeparation_perturb_le
    (NormedSpace.normalize (y + a')) (NormedSpace.normalize (z + a'))
    (NormedSpace.normalize (refinedGridMomentumCenter c n (max n m) k y a))
    (NormedSpace.normalize (refinedGridMomentumCenter c m (max n m) k z a))
  have hf := hk.2 k (Nat.lt_succ_self k)
  change pairGridSeparation c n m k y z a < dyadicScale k at hf
  change _ ≤ pairGridSeparation c n m k y z a + _ + _ at hb
  rw [dyadicScale_succ]
  linarith [h₁.2, h₂.2, dyadicScale_pos k]

theorem pairGridStopsAt_actual_near {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n m k : ℕ} {y z a a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hk : pairGridStopsAt c n m k y z a)
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (max n m + k) a)
      (c * dyadicScale (max n m + k))) :
    projectiveDirectionSeparation (NormedSpace.normalize (y + a'))
      (NormedSpace.normalize (z + a')) ≤ 4 * dyadicScale k := by
  cases k with
  | zero =>
    exact (projectiveDirectionSeparation_le_two
      (norm_normalize_le_one _) (norm_normalize_le_one _)).trans (by
        norm_num [dyadicScale])
  | succ k => exact pairGridStopsAt_actual_near_succ hc hsmall hn hm hk ha'

theorem radialGridStopsAt_enlarged_upper_succ {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n p k : ℕ} (hnp : n + 1 ≤ p) {y a a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c (n + 1) y a)
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (p + k) a)
      (c * dyadicScale (p + k))) :
    ‖y + a'‖ ≤ 5 * dyadicScale (n + 1) := by
  have hrad := radialGridStopsAt_radial_upper_succ hc hsmall hn
  have hδ := enlarged_dyadic_parameter_displacement hc ha'
  have hscale := dyadicScale_antitone (hnp.trans (Nat.le_add_right p k))
  have hs := mul_le_mul_of_nonneg_left hscale
    (mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) hc.le)
  have hsmall' := mul_le_mul_of_nonneg_right hsmall (dyadicScale_pos (n + 1)).le
  have hb : ‖a' - a‖ ≤ dyadicScale (n + 1) := by
    exact hδ.trans (by nlinarith only [hs, hsmall', dyadicScale_pos (n + 1)])
  have he : y + a' = (y + a) + (a' - a) := by abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hrad hb).trans_eq (by ring))

end HighDimensionalNeumannPolya
