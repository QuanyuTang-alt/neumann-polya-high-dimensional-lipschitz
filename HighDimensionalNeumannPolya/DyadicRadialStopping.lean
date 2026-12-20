module

public import HighDimensionalNeumannPolya.DyadicCoordinateGrid
public import Mathlib.Data.Nat.Find

/-!
First radial stopping in the actual nested momentum and parameter grids.
Every nonzero sum stops. Failure at the preceding level gives the
upper radial bound, and each stopped momentum cell is constant as a
stopping decision for the fixed parameter.
-/

@[expose] public noncomputable section

open Set Filter

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

def ownDyadicGridCenter (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  dyadicGridCenter c n (dyadicGridIndex c n x)

def radialGridMomentumCenter (c : ℝ) (n : ℕ) (y a : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ownDyadicGridCenter c n y + ownDyadicGridCenter c n a

def radialGridStopsAt (c : ℝ) (n : ℕ) (y a : EuclideanSpace ℝ ι) : Prop :=
  dyadicScale n ≤ ‖radialGridMomentumCenter c n y a‖ ∧
    ∀ l < n, ‖radialGridMomentumCenter c l y a‖ < dyadicScale l

def firstRadialGridLevel (c : ℝ) (y a : EuclideanSpace ℝ ι) : ℕ := by
  classical
  exact if h : ∃ n, dyadicScale n ≤ ‖radialGridMomentumCenter c n y a‖
    then Nat.find h else 0

theorem radialGridMomentumCenter_error {c : ℝ} (hc : 0 < c) (n : ℕ)
    (y a : EuclideanSpace ℝ ι) :
    ‖y + a - radialGridMomentumCenter c n y a‖ ≤
      Real.sqrt (Fintype.card ι) * c * dyadicScale n := by
  have h₁ := own_dyadicGridCenter_error hc n y
  have h₂ := own_dyadicGridCenter_error hc n a
  have he : y + a - radialGridMomentumCenter c n y a =
      (y - ownDyadicGridCenter c n y) + (a - ownDyadicGridCenter c n a) := by
    unfold radialGridMomentumCenter
    abel
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

theorem exists_radialGridStopping {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    (y a : EuclideanSpace ℝ ι) (hne : y + a ≠ 0) :
    ∃ n, dyadicScale n ≤ ‖radialGridMomentumCenter c n y a‖ := by
  have hpos := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (tendsto_dyadicScale_zero.eventually (gt_mem_nhds
      (by positivity : (0 : ℝ) < ‖y + a‖ / 2)))
  have hu := hn n le_rfl
  have hb := radialGridMomentumCenter_error hc n y a
  have hs := mul_le_mul_of_nonneg_right hsmall (dyadicScale_pos n).le
  have hnorm := norm_sub_norm_le (y + a) (radialGridMomentumCenter c n y a)
  exact ⟨n, by nlinarith⟩

theorem firstRadialGridLevel_stops {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    (y a : EuclideanSpace ℝ ι) (hne : y + a ≠ 0) :
    radialGridStopsAt c (firstRadialGridLevel c y a) y a := by
  classical
  have hex := exists_radialGridStopping hc hsmall y a hne
  unfold firstRadialGridLevel
  rw [dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun l hl => lt_of_not_ge (Nat.find_min hex hl)⟩

theorem radialGridStopsAt_unique {c : ℝ} {n m : ℕ} {y a : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m y a) :
    n = m := by
  apply le_antisymm <;> apply Nat.le_of_not_gt
  · intro hlt
    exact (hn.2 m hlt).not_ge hm.1
  · intro hlt
    exact (hm.2 n hlt).not_ge hn.1

theorem radialGridStopsAt_radial_lower {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n : ℕ} {y a : EuclideanSpace ℝ ι} (hn : radialGridStopsAt c n y a) :
    99 * dyadicScale n / 100 ≤ ‖y + a‖ := by
  have hb := radialGridMomentumCenter_error hc n y a
  have hs := mul_le_mul_of_nonneg_right hsmall (dyadicScale_pos n).le
  have hnorm := norm_sub_norm_le (radialGridMomentumCenter c n y a) (y + a)
  rw [norm_sub_rev] at hnorm
  nlinarith [hn.1, dyadicScale_pos n]

theorem radialGridStopsAt_radial_lower_sharp {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n : ℕ} {y a : EuclideanSpace ℝ ι} (hn : radialGridStopsAt c n y a) :
    999 * dyadicScale n / 1000 ≤ ‖y + a‖ := by
  have hb := radialGridMomentumCenter_error hc n y a
  have hs := mul_le_mul_of_nonneg_right hsmall (dyadicScale_pos n).le
  have hnorm := norm_sub_norm_le (radialGridMomentumCenter c n y a) (y + a)
  rw [norm_sub_rev] at hnorm
  nlinarith [hn.1, dyadicScale_pos n]

theorem radialGridStopsAt_radial_upper_succ {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n : ℕ} {y a : EuclideanSpace ℝ ι} (hn : radialGridStopsAt c (n + 1) y a) :
    ‖y + a‖ ≤ 4 * dyadicScale (n + 1) := by
  have hb := radialGridMomentumCenter_error hc n y a
  have hs := mul_le_mul_of_nonneg_right hsmall (dyadicScale_pos n).le
  have hnorm := norm_sub_norm_le (y + a) (radialGridMomentumCenter c n y a)
  have hf := hn.2 n (Nat.lt_succ_self n)
  rw [dyadicScale_succ]
  nlinarith [dyadicScale_pos n]

omit [Fintype ι] in
theorem dyadicGridIndex_eq_at_coarser {c : ℝ} {n l : ℕ} (hl : l ≤ n)
    {x y : EuclideanSpace ℝ ι} (h : dyadicGridIndex c n x = dyadicGridIndex c n y) :
    dyadicGridIndex c l x = dyadicGridIndex c l y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [dyadicGridIndex_coarsen c l k x, dyadicGridIndex_coarsen c l k y, h]

theorem radialGridStopsAt_const_on_cell {c : ℝ} (hc : 0 < c) {n : ℕ}
    {y x a : EuclideanSpace ℝ ι} (hn : radialGridStopsAt c n y a)
    (hx : x ∈ dyadicGridCell c n (dyadicGridIndex c n y)) :
    radialGridStopsAt c n x a := by
  have he := (mem_dyadicGridCell_iff hc n _ x).mp hx
  have hec (l : ℕ) (hl : l ≤ n) :
      radialGridMomentumCenter c l x a = radialGridMomentumCenter c l y a := by
    unfold radialGridMomentumCenter ownDyadicGridCenter
    rw [dyadicGridIndex_eq_at_coarser hl he]
  exact ⟨by simpa only [hec n le_rfl] using hn.1,
    fun l hl => by simpa only [hec l hl.le] using hn.2 l hl⟩

theorem radialStoppedCells_disjoint {c : ℝ} (hc : 0 < c) {n m : ℕ}
    {y x a : EuclideanSpace ℝ ι} (hn : radialGridStopsAt c n y a)
    (hm : radialGridStopsAt c m x a) (hne : n ≠ m) :
    Disjoint (dyadicGridCell c n (dyadicGridIndex c n y))
      (dyadicGridCell c m (dyadicGridIndex c m x)) := by
  apply Set.disjoint_left.mpr
  intro z hzn hzm
  exact hne (radialGridStopsAt_unique
    (radialGridStopsAt_const_on_cell hc hn hzn)
    (radialGridStopsAt_const_on_cell hc hm hzm))

theorem radialGridStopsAt_enlarged_parameter {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n : ℕ} {y a a' : EuclideanSpace ℝ ι} (hn : radialGridStopsAt c n y a)
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c n a)
      (c * dyadicScale n)) :
    98 * dyadicScale n / 100 ≤ ‖y + a'‖ ∧
      ‖NormedSpace.normalize (y + a') -
        NormedSpace.normalize (radialGridMomentumCenter c n y a)‖ ≤ 1 / 1000 := by
  have hy := halfOpenCoordinateCell_subset_closed _ _
    (mem_own_dyadicGridCell hc n y)
  have hy' : y ∈ closedCoordinateCell (ownDyadicGridCenter c n y)
      (c * dyadicScale n * 1) := by
    intro i
    have hi := hy i
    change |y i - ownDyadicGridCenter c n y i| ≤ c * dyadicScale n / 2 at hi
    exact hi.trans (by nlinarith [mul_pos hc (dyadicScale_pos n)])
  have hcenter : 99 * dyadicScale n / 100 ≤
      ‖ownDyadicGridCenter c n y + ownDyadicGridCenter c n a‖ := by
    change 99 * dyadicScale n / 100 ≤ ‖radialGridMomentumCenter c n y a‖
    nlinarith [hn.1, dyadicScale_pos n]
  apply enlargedCoordinateMomentumCell_stability (dyadicScale_pos n)
    (by norm_num) (by norm_num) hc.le (dyadicScale_pos n).le
    (by simp) hsmall hcenter hy' ha'

end HighDimensionalNeumannPolya
