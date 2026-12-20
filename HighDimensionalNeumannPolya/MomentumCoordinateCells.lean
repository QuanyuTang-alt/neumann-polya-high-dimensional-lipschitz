module

public import HighDimensionalNeumannPolya.NormalizedMomentumStability
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Actual Euclidean coordinate cells. Coordinate radii give the exact
square-root-of-dimension diameter bound. Adding endpoint and parameter
cells supplies the perturbation estimate for enlarged momentum cells.
-/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

def closedCoordinateCell (center : EuclideanSpace ℝ ι) (radius : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, |x i - center i| ≤ radius}

def halfOpenCoordinateCell (center : EuclideanSpace ℝ ι) (radius : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, center i - radius ≤ x i ∧ x i < center i + radius}

omit [Fintype ι] in
theorem halfOpenCoordinateCell_subset_closed (center : EuclideanSpace ℝ ι) (radius : ℝ) :
    halfOpenCoordinateCell center radius ⊆ closedCoordinateCell center radius := by
  intro x hx i
  exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem norm_le_sqrt_card_mul_of_coordinate_bound
    (x : EuclideanSpace ℝ ι) {a : ℝ} (ha : 0 ≤ a) (hx : ∀ i, |x i| ≤ a) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * a := by
  have hsq : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * a ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : ι, a ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).mpr (hx i)
      _ = _ := by simp
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  have hnonneg := Real.sqrt_nonneg (Fintype.card ι : ℝ)
  apply (sq_le_sq₀ (norm_nonneg x) (mul_nonneg hnonneg ha)).mp
  rwa [mul_pow, hsqrt]

theorem closedCoordinateCell_norm_sub_le
    {x center : EuclideanSpace ℝ ι} {radius : ℝ} (hr : 0 ≤ radius)
    (hx : x ∈ closedCoordinateCell center radius) :
    ‖x - center‖ ≤ Real.sqrt (Fintype.card ι) * radius := by
  change ∀ i, |x i - center i| ≤ radius at hx
  exact norm_le_sqrt_card_mul_of_coordinate_bound _ hr (by simpa using hx)

theorem closedCoordinateCell_add_norm_sub_le
    {x y center₁ center₂ : EuclideanSpace ℝ ι} {radius₁ radius₂ : ℝ}
    (hr₁ : 0 ≤ radius₁) (hr₂ : 0 ≤ radius₂)
    (hx : x ∈ closedCoordinateCell center₁ radius₁)
    (hy : y ∈ closedCoordinateCell center₂ radius₂) :
    ‖x + y - (center₁ + center₂)‖ ≤
      Real.sqrt (Fintype.card ι) * (radius₁ + radius₂) := by
  have he : x + y - (center₁ + center₂) = (x - center₁) + (y - center₂) := by abel
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add (closedCoordinateCell_norm_sub_le hr₁ hx)
      (closedCoordinateCell_norm_sub_le hr₂ hy)).trans_eq (by ring))

theorem enlargedCoordinateMomentumCell_stability
    {x a centerX centerA : EuclideanSpace ℝ ι} {u θ c h : ℝ}
    (hu : 0 < u) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (hhu : h ≤ u * θ)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    (hcenter : 99 * u / 100 ≤ ‖centerX + centerA‖)
    (hx : x ∈ closedCoordinateCell centerX (c * u * θ))
    (ha : a ∈ closedCoordinateCell centerA (c * h)) :
    98 * u / 100 ≤ ‖x + a‖ ∧
      ‖NormedSpace.normalize (x + a) - NormedSpace.normalize (centerX + centerA)‖ ≤
        θ / 1000 := by
  apply enlargedMomentumCell_stability hu hθ hθ1 hcenter
  have hb := closedCoordinateCell_add_norm_sub_le
    (by positivity : 0 ≤ c * u * θ) (mul_nonneg hc hh) hx ha
  have hrad : c * u * θ + c * h ≤ 2 * c * (u * θ) := by
    have hmul := mul_le_mul_of_nonneg_left hhu hc
    nlinarith
  have hsum := mul_le_mul_of_nonneg_left hrad
    (Real.sqrt_nonneg (Fintype.card ι : ℝ))
  have hscale := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hu.le hθ.le)
  exact hb.trans (by nlinarith only [hsum, hscale])

end HighDimensionalNeumannPolya
