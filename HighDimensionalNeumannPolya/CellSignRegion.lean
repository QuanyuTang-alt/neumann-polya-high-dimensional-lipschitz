module

public import HighDimensionalNeumannPolya.FrozenProductBounds
public import HighDimensionalNeumannPolya.UnitVolumeChart
public import Mathlib.Analysis.Convex.Basic

/-! Convex neighborhoods for the local real inequalities on parameter
cells. Their construction is independent of the matrix entries. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {n : ℕ} {ι : Type*} [Fintype ι]

def openParameterCube (n : ℕ) (r : ℝ) : Set (ParameterSpace n) :=
  {x | ∀ i, |x i| < r}

theorem openParameterCube_open (n : ℕ) (r : ℝ) : IsOpen (openParameterCube n r) := by
  unfold openParameterCube
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

theorem strict_convex_combination {a b x y r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (hx : r < x) (hy : r < y) : r < a*x+b*y := by
  rcases ha.eq_or_lt with he|he
  · subst a
    simp_all
  · nlinarith only [mul_lt_mul_of_pos_left hx he, mul_le_mul_of_nonneg_left hy.le hb,
      congrArg (fun z => z*r) hab]

theorem openParameterCube_convex (n : ℕ) (r : ℝ) : Convex ℝ (openParameterCube n r) := by
  intro x hx y hy a b ha hb hab i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_lt]
  have hx' := abs_lt.mp (hx i)
  have hy' := abs_lt.mp (hy i)
  exact ⟨strict_convex_combination ha hb hab hx'.1 hy'.1,
    by linarith only [strict_convex_combination ha hb hab (neg_lt_neg hx'.2) (neg_lt_neg hy'.2)]⟩

def cellSignRegion (v : ParameterSpace n) (w : ι → ParameterSpace n) (σ g : ℝ) :
    Set (ParameterSpace n) :=
  {x | ∀ i, g < σ * ⟪v, w i + x⟫_ℝ}

theorem cellSignRegion_open (v : ParameterSpace n) (w : ι → ParameterSpace n) (σ g : ℝ) :
    IsOpen (cellSignRegion v w σ g) := by
  unfold cellSignRegion
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const (by fun_prop)

omit [Fintype ι] in
theorem cellSignRegion_convex (v : ParameterSpace n) (w : ι → ParameterSpace n) (σ g : ℝ) :
    Convex ℝ (cellSignRegion v w σ g) := by
  intro x hx y hy a b ha hb hab i
  have he : w i + (a • x + b • y) = a • (w i+x) + b • (w i+y) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact (strict_convex_combination ha hb hab (hx i) (hy i)).trans_eq (by ring)

theorem cellMajorant_in_cube {r h : ℝ} (hr : 0 < r) (x : ParameterSpace n) (hh : 0 < h) :
    tsupport (complexCoordinateCellDensityMajorant (equalWidthDensity (Fin n) r) x h) ⊆
      openParameterCube n r ∩ closedCoordinateCell x h := by
  intro z hz
  have hreal : z ∈ tsupport (coordinateCellDensityMajorant (equalWidthDensity (Fin n) r) x h) :=
    closure_mono (t := Function.support (coordinateCellDensityMajorant (equalWidthDensity (Fin n) r) x h))
      (s := Function.support (complexCoordinateCellDensityMajorant (equalWidthDensity (Fin n) r) x h))
      (fun y hy he => hy (by simp [complexCoordinateCellDensityMajorant, he])) hz
  refine ⟨?_, coordinateCellDensityMajorant_tsupport_subset _ _ hh hreal⟩
  have hbase : z ∈ tsupport (equalWidthDensity (Fin n) r) :=
    closure_mono (t := Function.support (equalWidthDensity (Fin n) r))
      (s := Function.support (coordinateCellDensityMajorant (equalWidthDensity (Fin n) r) x h))
      (fun y hy he => hy (by simp [coordinateCellDensityMajorant, he])) hreal
  intro i
  have hi := equalWidthDensity_support (Fin n) hr hbase i
  rw [PiLp.zero_apply, sub_zero] at hi
  exact hi.trans_lt (half_lt_self hr)

end HighDimensionalNeumannPolya
