module

public import HighDimensionalNeumannPolya.MomentumCoordinateCells
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
The actual half-open dyadic coordinate grid. Every point has a unique
integer cell index. The index of a coarser cell is obtained by integer
division, so refinement gives literal containment of cells.
-/

@[expose] public noncomputable section

open Set Filter

namespace HighDimensionalNeumannPolya

def dyadicScale (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  unfold dyadicScale
  positivity

theorem dyadicScale_succ (n : ℕ) :
    dyadicScale (n + 1) = dyadicScale n / 2 := by
  simp [dyadicScale, pow_succ, div_eq_mul_inv]

theorem dyadicScale_add (n k : ℕ) :
    dyadicScale (n + k) * (2 : ℝ) ^ k = dyadicScale n := by
  simp only [dyadicScale, pow_add]
  calc
    _ = (1 / 2 : ℝ) ^ n * (((1 / 2 : ℝ) * 2) ^ k) := by rw [mul_pow]; ring
    _ = _ := by norm_num

theorem dyadicScale_add_eq_mul (n k : ℕ) :
    dyadicScale (n + k) = dyadicScale n * dyadicScale k := by
  exact pow_add _ _ _

theorem dyadicScale_le_one (n : ℕ) : dyadicScale n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadicScale_antitone : Antitone dyadicScale := by
  intro n m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [dyadicScale_add_eq_mul]
  exact (mul_le_mul_of_nonneg_left (dyadicScale_le_one k)
    (dyadicScale_pos n).le).trans_eq (mul_one _)

theorem dyadicScale_max (n m : ℕ) :
    dyadicScale (max n m) = min (dyadicScale n) (dyadicScale m) := by
  rcases le_total n m with h | h
  · rw [max_eq_right h, min_eq_right (dyadicScale_antitone h)]
  · rw [max_eq_left h, min_eq_left (dyadicScale_antitone h)]

theorem tendsto_dyadicScale_zero : Tendsto dyadicScale atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {ι : Type*}

def dyadicGridWidth (c : ℝ) (n : ℕ) : ℝ := c * dyadicScale n

def dyadicGridIndex (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) : ι → ℤ :=
  fun i => ⌊x i / dyadicGridWidth c n⌋

def dyadicGridCenter (c : ℝ) (n : ℕ) (j : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => dyadicGridWidth c n * ((j i : ℝ) + 1 / 2))

def dyadicGridCell (c : ℝ) (n : ℕ) (j : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  halfOpenCoordinateCell (dyadicGridCenter c n j) (dyadicGridWidth c n / 2)

theorem dyadicGridWidth_pos {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < dyadicGridWidth c n := mul_pos hc (dyadicScale_pos n)

theorem dyadicGridWidth_add (c : ℝ) (n k : ℕ) :
    dyadicGridWidth c (n + k) * (2 : ℝ) ^ k = dyadicGridWidth c n := by
  unfold dyadicGridWidth
  rw [mul_assoc, dyadicScale_add]

theorem mem_dyadicGridCell_iff {c : ℝ} (hc : 0 < c) (n : ℕ)
    (j : ι → ℤ) (x : EuclideanSpace ℝ ι) :
    x ∈ dyadicGridCell c n j ↔ dyadicGridIndex c n x = j := by
  have hw := dyadicGridWidth_pos hc n
  change (∀ i, dyadicGridWidth c n * ((j i : ℝ) + 1 / 2) -
      dyadicGridWidth c n / 2 ≤ x i ∧
      x i < dyadicGridWidth c n * ((j i : ℝ) + 1 / 2) +
        dyadicGridWidth c n / 2) ↔ (fun i => ⌊x i / dyadicGridWidth c n⌋) = j
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [Int.floor_eq_iff, le_div_iff₀ hw, div_lt_iff₀ hw]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem mem_own_dyadicGridCell {c : ℝ} (hc : 0 < c) (n : ℕ)
    (x : EuclideanSpace ℝ ι) :
    x ∈ dyadicGridCell c n (dyadicGridIndex c n x) :=
  (mem_dyadicGridCell_iff hc n _ x).mpr rfl

theorem existsUnique_dyadicGridCell {c : ℝ} (hc : 0 < c) (n : ℕ)
    (x : EuclideanSpace ℝ ι) :
    ∃! j : ι → ℤ, x ∈ dyadicGridCell c n j := by
  refine ⟨dyadicGridIndex c n x, mem_own_dyadicGridCell hc n x, ?_⟩
  intro j hj
  exact ((mem_dyadicGridCell_iff hc n j x).mp hj).symm

theorem dyadicGridCells_pairwise_disjoint {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Pairwise (fun j l : ι → ℤ => Disjoint (dyadicGridCell c n j)
      (dyadicGridCell c n l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro x hxj hxl
  apply hjl
  exact ((mem_dyadicGridCell_iff hc n j x).mp hxj).symm.trans
    ((mem_dyadicGridCell_iff hc n l x).mp hxl)

theorem dyadicGridIndex_coarsen (c : ℝ) (n k : ℕ) (x : EuclideanSpace ℝ ι) :
    dyadicGridIndex c n x =
      fun i => dyadicGridIndex c (n + k) x i / (2 : ℕ) ^ k := by
  funext i
  unfold dyadicGridIndex
  rw [← dyadicGridWidth_add c n k, div_mul_eq_div_div]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    Int.floor_div_natCast (x i / dyadicGridWidth c (n + k)) ((2 : ℕ) ^ k)

theorem dyadicGridCell_refinement_subset {c : ℝ} (hc : 0 < c) (n k : ℕ)
    (j : ι → ℤ) :
    dyadicGridCell c (n + k) j ⊆
      dyadicGridCell c n (fun i => j i / (2 : ℕ) ^ k) := by
  intro x hx
  apply (mem_dyadicGridCell_iff hc n _ x).mpr
  rw [dyadicGridIndex_coarsen c n k, (mem_dyadicGridCell_iff hc (n + k) j x).mp hx]

theorem own_dyadicGridCell_refinement_subset {c : ℝ} (hc : 0 < c) (n k : ℕ)
    (x : EuclideanSpace ℝ ι) :
    dyadicGridCell c (n + k) (dyadicGridIndex c (n + k) x) ⊆
      dyadicGridCell c n (dyadicGridIndex c n x) := by
  rw [dyadicGridIndex_coarsen c n k x]
  exact dyadicGridCell_refinement_subset hc n k _

variable [Fintype ι]

theorem dyadicGridCell_norm_sub_le {c : ℝ} (hc : 0 < c) (n : ℕ)
    {j : ι → ℤ} {x : EuclideanSpace ℝ ι} (hx : x ∈ dyadicGridCell c n j) :
    ‖x - dyadicGridCenter c n j‖ ≤
      Real.sqrt (Fintype.card ι) * (dyadicGridWidth c n / 2) :=
  closedCoordinateCell_norm_sub_le (by positivity [dyadicGridWidth_pos hc n])
    (halfOpenCoordinateCell_subset_closed _ _ hx)

theorem own_dyadicGridCenter_error {c : ℝ} (hc : 0 < c) (n : ℕ)
    (x : EuclideanSpace ℝ ι) :
    ‖x - dyadicGridCenter c n (dyadicGridIndex c n x)‖ ≤
      Real.sqrt (Fintype.card ι) * (c * dyadicScale n / 2) :=
  dyadicGridCell_norm_sub_le hc n (mem_own_dyadicGridCell hc n x)

end HighDimensionalNeumannPolya
