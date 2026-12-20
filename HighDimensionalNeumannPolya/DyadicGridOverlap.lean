module

public import HighDimensionalNeumannPolya.DyadicCoordinateGrid
public import HighDimensionalNeumannPolya.CoordinateCellDensityMajorant
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

/-!
A doubled dyadic grid has a dimension-only overlap bound. This is proved
from the actual integer indices, with no truncation of the grid scale.
It bounds sums of nonnegative integrals over any finite set of doubled
cells against the original measure.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators Classical

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

def doubledDyadicGridCell (c : ℝ) (n : ℕ) (j : ι → ℤ) :
    Set (EuclideanSpace ℝ ι) :=
  closedCoordinateCell (dyadicGridCenter c n j) (dyadicGridWidth c n)

def dyadicGridOverlapCandidates (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    Finset (ι → ℤ) := by
  classical
  exact Fintype.piFinset fun i =>
    Finset.Icc (dyadicGridIndex c n x i - 2) (dyadicGridIndex c n x i + 2)

omit [Fintype ι] in
theorem mem_doubledDyadicGridCell_index_bound {c : ℝ} (hc : 0 < c) (n : ℕ)
    {j : ι → ℤ} {x : EuclideanSpace ℝ ι} (hx : x ∈ doubledDyadicGridCell c n j) (i : ι) :
    dyadicGridIndex c n x i - 2 ≤ j i ∧ j i ≤ dyadicGridIndex c n x i + 2 := by
  have hw := dyadicGridWidth_pos hc n
  have hi := abs_le.mp (hx i)
  change -(dyadicGridWidth c n) ≤
    x i - dyadicGridWidth c n * ((j i : ℝ) + 1 / 2) ∧
      x i - dyadicGridWidth c n * ((j i : ℝ) + 1 / 2) ≤ dyadicGridWidth c n at hi
  have hlo := (le_div_iff₀ hw).mp (Int.floor_le (x i / dyadicGridWidth c n))
  have hhi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x i / dyadicGridWidth c n))
  have h₁ : (⌊x i / dyadicGridWidth c n⌋ : ℝ) - 2 ≤ (j i : ℝ) := by
    nlinarith
  have h₂ : (j i : ℝ) ≤ (⌊x i / dyadicGridWidth c n⌋ : ℝ) + 2 := by
    nlinarith
  unfold dyadicGridIndex
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

theorem doubledDyadicGridCell_index_mem_candidates {c : ℝ} (hc : 0 < c) (n : ℕ)
    {j : ι → ℤ} {x : EuclideanSpace ℝ ι} (hx : x ∈ doubledDyadicGridCell c n j) :
    j ∈ dyadicGridOverlapCandidates c n x := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Finset.mem_Icc.mpr (mem_doubledDyadicGridCell_index_bound hc n hx i)

theorem dyadicGridOverlapCandidates_card (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    (dyadicGridOverlapCandidates c n x).card = 5 ^ Fintype.card ι := by
  classical
  unfold dyadicGridOverlapCandidates
  rw [Fintype.card_piFinset]
  have he (i : ι) : (Finset.Icc (dyadicGridIndex c n x i - 2)
      (dyadicGridIndex c n x i + 2)).card = 5 := by
    rw [Int.card_Icc]
    have h : dyadicGridIndex c n x i + 2 + 1 - (dyadicGridIndex c n x i - 2) = 5 := by
      omega
    rw [h]
    rfl
  simp only [he, Finset.prod_const, Finset.card_univ]

theorem doubledDyadicGridCell_overlap_le {c : ℝ} (hc : 0 < c) (n : ℕ)
    (J : Finset (ι → ℤ)) (x : EuclideanSpace ℝ ι) :
    (J.filter fun j => x ∈ doubledDyadicGridCell c n j).card ≤ 5 ^ Fintype.card ι := by
  classical
  rw [← dyadicGridOverlapCandidates_card c n x]
  apply Finset.card_le_card
  intro j hj
  exact doubledDyadicGridCell_index_mem_candidates hc n (Finset.mem_filter.mp hj).2

omit [Fintype ι] in
theorem doubledDyadicGridCell_isClosed (c : ℝ) (n : ℕ) (j : ι → ℤ) :
    IsClosed (doubledDyadicGridCell c n j) :=
  closedCoordinateCell_isClosed _ _

theorem sum_doubledDyadicGridCell_indicator_le {c : ℝ} (hc : 0 < c) (n : ℕ)
    (J : Finset (ι → ℤ)) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : EuclideanSpace ℝ ι) :
    (∑ j ∈ J, (doubledDyadicGridCell c n j).indicator f x) ≤
      (5 ^ Fintype.card ι : ℝ) * f x := by
  classical
  have hcard : ((J.filter fun j => x ∈ doubledDyadicGridCell c n j).card : ℝ) ≤
      (5 ^ Fintype.card ι : ℝ) := by
    exact_mod_cast doubledDyadicGridCell_overlap_le hc n J x
  calc
    _ = ∑ j ∈ J.filter (fun j => x ∈ doubledDyadicGridCell c n j), f x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Set.indicator_apply]
    _ = ((J.filter fun j => x ∈ doubledDyadicGridCell c n j).card : ℝ) * f x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (hf x)

theorem sum_integral_doubledDyadicGridCell_le {c : ℝ} (hc : 0 < c) (n : ℕ)
    (J : Finset (ι → ℤ)) (μ : Measure (EuclideanSpace ℝ ι))
    {f : EuclideanSpace ℝ ι → ℝ} (hfi : Integrable f μ) (hf : ∀ x, 0 ≤ f x) :
    (∑ j ∈ J, ∫ x in doubledDyadicGridCell c n j, f x ∂μ) ≤
      (5 ^ Fintype.card ι : ℝ) * ∫ x, f x ∂μ := by
  classical
  have hji (j : ι → ℤ) :
      Integrable ((doubledDyadicGridCell c n j).indicator f) μ :=
    hfi.indicator (doubledDyadicGridCell_isClosed c n j).measurableSet
  simp_rw [← integral_indicator (doubledDyadicGridCell_isClosed c n _).measurableSet]
  rw [← integral_finsetSum J (fun j _ => hji j), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum J (fun j _ => hji j))
    (hfi.const_mul _) (sum_doubledDyadicGridCell_indicator_le hc n J hf)

end HighDimensionalNeumannPolya
