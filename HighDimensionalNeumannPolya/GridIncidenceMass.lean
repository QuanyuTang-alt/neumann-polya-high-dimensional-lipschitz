module

public import HighDimensionalNeumannPolya.GridTubeIncidence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The volume factor compensating the cost of resolving a pair.
The bound is for a sum of masses, without even discarding overlaps. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {c L g : ℝ} {n m k : ℕ}
  {y z : EuclideanSpace ℝ ι}

theorem closedCoordinateCell_compact (x : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (closedCoordinateCell x r) := by
  refine (isCompact_closedBall x (Real.sqrt (Fintype.card ι) * r)).of_isClosed_subset
    (closedCoordinateCell_isClosed _ _) (fun y hy => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact closedCoordinateCell_norm_sub_le hr hy

theorem volume_real_closedCoordinateCell (x : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedCoordinateCell x r) = (2*r)^Fintype.card ι := by
  let lo := fun i => x i - r
  let hi := fun i => x i + r
  have hle : lo ≤ hi := fun i => by dsimp only [lo,hi]; linarith
  have he : closedCoordinateCell x r = WithLp.ofLp ⁻¹' Icc lo hi := by
    ext z
    change (∀ i, |z i - x i| ≤ r) ↔ (∀ i, lo i ≤ z i) ∧ (∀ i, z i ≤ hi i)
    simp only [lo, hi, abs_le, ← forall_and]
    exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  rw [measureReal_def, he, (PiLp.volume_preserving_ofLp ι).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal hle]
  simp only [lo, hi, show ∀ t : ℝ, t+r-(t-r) = 2*r by intro t; ring,
    Finset.prod_const, Finset.card_univ]

theorem volume_real_doubledGrid (hc : 0 < c) (n : ℕ) (j : ι → ℤ) :
    volume.real (doubledDyadicGridCell c n j) =
      (2*c)^Fintype.card ι * dyadicScale n ^ Fintype.card ι := by
  rw [doubledDyadicGridCell, volume_real_closedCoordinateCell _
    (dyadicGridWidth_pos hc n).le, dyadicGridWidth, ← mul_assoc, mul_pow]

theorem grid_incidence_volume (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000) (hL : 4 ≤ L)
    (i : ι) (hg : 0 < g) (hw : g ≤ |(y-z) i|) (J : Finset (ι → ℤ))
    (h : ∀ j ∈ J, let a := dyadicGridCenter c (max n m + k) j
      GridSelection c n m k y z a ∧ ‖y+a‖ ≤ L ∧ ‖z+a‖ ≤ L) :
    (∑ j ∈ J, volume.real (doubledDyadicGridCell c (max n m + k) j)) ≤
      gridTubeCost (Fintype.card ι) c (L * (2*L) / g) (8 * L^2 / g) *
        (2*c)^Fintype.card ι * dyadicScale (max n m+k)^(Fintype.card ι - 1) := by
  have hb := grid_incidence_bound hc hsmall hL i hg hw J h
  have hp := dyadicScale_pos (max n m+k)
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [volume_real_doubledGrid hc, Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2*c)^Fintype.card ι))
    (by positivity))
  have he : dyadicScale (max n m+k)^Fintype.card ι =
      dyadicScale (max n m+k) * dyadicScale (max n m+k)^(Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard]
  rw [he]
  exact le_of_eq (by ring)

end HighDimensionalNeumannPolya
