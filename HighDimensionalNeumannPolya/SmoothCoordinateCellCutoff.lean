module

public import HighDimensionalNeumannPolya.MomentumCoordinateCells
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Actual smooth cutoffs for coordinate cubes. A bump in the coordinate
supremum norm is transported to Euclidean space. The cutoff equals one
on the half-size cube, vanishes outside the full cube, and has compact
support. Every actual iterated derivative has the expected scale bound.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable (ι : Type*) [Fintype ι]

def coordinateUnitBump : ContDiffBump (0 : ι → ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def coordinateUnitCutoff (x : EuclideanSpace ℝ ι) : ℝ :=
  coordinateUnitBump ι (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ) x)

theorem coordinateUnitCutoff_smooth : ContDiff ℝ ∞ (coordinateUnitCutoff ι) :=
  (coordinateUnitBump ι).contDiff.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).contDiff

theorem coordinateUnitCutoff_compact : HasCompactSupport (coordinateUnitCutoff ι) :=
  (coordinateUnitBump ι).hasCompactSupport.comp_homeomorph
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph

def scaledCoordinateCutoff (center : EuclideanSpace ℝ ι) (h : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  coordinateUnitCutoff ι (h⁻¹ • (x - center))

theorem scaledCoordinateCutoff_smooth (center : EuclideanSpace ℝ ι) (h : ℝ) :
    ContDiff ℝ ∞ (scaledCoordinateCutoff ι center h) :=
  (coordinateUnitCutoff_smooth ι).comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem scaledCoordinateCutoff_nonneg (center x : EuclideanSpace ℝ ι) (h : ℝ) :
    0 ≤ scaledCoordinateCutoff ι center h x :=
  (coordinateUnitBump ι).nonneg

theorem scaledCoordinateCutoff_le_one (center x : EuclideanSpace ℝ ι) (h : ℝ) :
    scaledCoordinateCutoff ι center h x ≤ 1 :=
  (coordinateUnitBump ι).le_one

theorem scaledCoordinateCutoff_one (center x : EuclideanSpace ℝ ι) {h : ℝ}
    (hh : 0 < h) (hx : x ∈ closedCoordinateCell center (h / 2)) :
    scaledCoordinateCutoff ι center h x = 1 := by
  apply (coordinateUnitBump ι).one_of_mem_closedBall
  change ‖(fun i : ι => h⁻¹ * (x i - center i)) - 0‖ ≤ 1 / 2
  rw [sub_zero]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hh]
  have hi : |x i - center i| ≤ h / 2 := hx i
  exact (inv_mul_le_iff₀ hh).mpr (by linarith)

theorem scaledCoordinateCutoff_zero_of_coordinate
    (center x : EuclideanSpace ℝ ι) {h : ℝ} (hh : 0 < h)
    (i : ι) (hx : h ≤ |x i - center i|) :
    scaledCoordinateCutoff ι center h x = 0 := by
  apply (coordinateUnitBump ι).zero_of_le_dist
  change 1 ≤ ‖(fun j : ι => h⁻¹ * (x j - center j)) - 0‖
  rw [sub_zero]
  apply le_trans _ (norm_le_pi_norm (fun j : ι => h⁻¹ * (x j - center j)) i)
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hh]
  exact (le_inv_mul_iff₀ hh).mpr (by simpa using hx)

theorem scaledCoordinateCutoff_zero_off_cell
    (center x : EuclideanSpace ℝ ι) {h : ℝ} (hh : 0 < h)
    (hx : x ∉ closedCoordinateCell center h) :
    scaledCoordinateCutoff ι center h x = 0 := by
  classical
  change ¬ ∀ i, |x i - center i| ≤ h at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  exact scaledCoordinateCutoff_zero_of_coordinate ι center x hh i (le_of_not_ge hi)

theorem scaledCoordinateCutoff_compact (center : EuclideanSpace ℝ ι)
    {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (scaledCoordinateCutoff ι center h) := by
  apply HasCompactSupport.intro
    (isCompact_closedBall center (Real.sqrt (Fintype.card ι) * h))
  intro x hx
  apply scaledCoordinateCutoff_zero_off_cell ι center x hh
  intro hcell
  apply hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact closedCoordinateCell_norm_sub_le hh.le hcell

theorem iteratedFDeriv_scaledCoordinateCutoff (center x : EuclideanSpace ℝ ι)
    (h : ℝ) (a : ℕ) :
    iteratedFDeriv ℝ a (scaledCoordinateCutoff ι center h) x =
      h⁻¹ ^ a • iteratedFDeriv ℝ a (coordinateUnitCutoff ι) (h⁻¹ • (x - center)) := by
  change iteratedFDeriv ℝ a
    (fun z => (fun y => coordinateUnitCutoff ι (h⁻¹ • y)) (z - center)) x = _
  rw [iteratedFDeriv_comp_sub (𝕜 := ℝ)
    (f := fun y : EuclideanSpace ℝ ι => coordinateUnitCutoff ι (h⁻¹ • y)) a center x]
  exact congrFun (iteratedFDeriv_comp_const_smul h⁻¹
    ((coordinateUnitCutoff_smooth ι).of_le (by simp : (a : WithTop ℕ∞) ≤ ∞))) (x - center)

theorem exists_scaledCoordinateCutoff_derivative_bound (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ center x : EuclideanSpace ℝ ι, ∀ h : ℝ, 0 < h →
      ‖iteratedFDeriv ℝ a (scaledCoordinateCutoff ι center h) x‖ ≤ B * h⁻¹ ^ a := by
  obtain ⟨B, hB⟩ := ((coordinateUnitCutoff_compact ι).iteratedFDeriv a).exists_bound_of_continuous
    ((coordinateUnitCutoff_smooth ι).continuous_iteratedFDeriv (by simp))
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro center x h hh
  rw [iteratedFDeriv_scaledCoordinateCutoff, norm_smul, Real.norm_eq_abs,
    abs_pow, abs_inv, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left ((hB _).trans (by linarith [le_abs_self B]))
    (pow_nonneg (inv_nonneg.mpr hh.le) a)).trans_eq (mul_comm _ _)

end HighDimensionalNeumannPolya
