module

public import HighDimensionalNeumannPolya.ProjectiveTube
public import HighDimensionalNeumannPolya.GridSelection

/-!
A deterministic substitute for the second random frame. When the
projected displacement has one known large component, only O(1/h)
parameter cells can select a fixed pair at the scale h, even if the
momenta are antiparallel. This gives a joint estimate on both the
radial and angular degeneracies.
-/

@[expose] public noncomputable section
open NormedSpace
namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {c L D g : ℝ} {n m k : ℕ}
  {y z a : EuclideanSpace ℝ ι}

def gridTubeCost (K : ℕ) (c L D : ℝ) := (2 * (L/c) + 4) * (2 * (D/c) + 7)^K

theorem grid_tube_scale_bound (hc : 0 < c) (m k : ℕ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (b v : EuclideanSpace ℝ ι) (hv : ‖v‖ ≤ 1) (J : Finset (ι → ℤ))
    (h : ∀ j ∈ J, InGridTube b v (dyadicGridCenter c (m+k) j)
      (L * dyadicScale m) (D * dyadicScale (m+k))) :
    (J.card : ℝ) * dyadicScale k ≤ gridTubeCost (Fintype.card ι) c L D := by
  have hs := dyadic_tube_count hc (m+k) (div_nonneg hD hc.le)
    (mul_nonneg hL (dyadicScale_pos m).le) b v hv J (by
      rw [dyadicGridWidth, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
      exact h)
  have hm := dyadicScale_pos m
  have hk := dyadicScale_pos k
  rw [gridTubeCost]
  apply (mul_le_mul_of_nonneg_right hs hk.le).trans
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [add_mul, dyadicGridWidth, dyadicScale_add_eq_mul]
  refine add_le_add (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (dyadicScale_le_one k) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (mul_one 4))
  field_simp

theorem GridSelection.swap (s : GridSelection c n m k y z a) :
    GridSelection c m n k z y a := by
  have he (j : ℕ) : pairGridSeparation c m n j z y a =
      pairGridSeparation c n m j y z a := by
    rw [pairGridSeparation, pairGridSeparation, max_comm m n,
      projectiveDirectionSeparation_comm]
  exact ⟨s.snd, s.fst, by simpa only [pairGridStopsAt, he] using s.pair⟩

theorem grid_partner_bound (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000) (hL : 4 ≤ L)
    (J : Finset (ι → ℤ))
    (h : ∀ j ∈ J, let z := dyadicGridCenter c (m+k) j
      GridSelection c n m k y z a ∧ ‖z+a‖ ≤ L) :
    (J.card : ℝ) * dyadicScale k ≤ gridTubeCost (Fintype.card ι) c L (4*L) := by
  have hL' : 0 ≤ L := by linarith
  apply grid_tube_scale_bound hc m k hL' (by positivity) (-a) (normalize (y+a))
    (norm_normalize_le_one _)
  intro j hj
  obtain ⟨hs,hz⟩ := h j hj
  have hr := radial_upper_of_bound hc hsmall hL hs.snd hz
  have he : 4*L * dyadicScale (m+k) = L * dyadicScale m * (4*dyadicScale k) := by
    rw [dyadicScale_add_eq_mul]
    ring
  rw [he]
  exact projective_partner_tube (mul_nonneg (by norm_num) (dyadicScale_pos k).le)
    hr (hs.near hc hsmall)

theorem grid_incidence_bound (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000) (hL : 4 ≤ L)
    (i : ι) (hg : 0 < g) (hw : g ≤ |(y-z) i|) (J : Finset (ι → ℤ))
    (h : ∀ j ∈ J, let a := dyadicGridCenter c (max n m + k) j
      GridSelection c n m k y z a ∧ ‖y+a‖ ≤ L ∧ ‖z+a‖ ≤ L) :
    (J.card : ℝ) * dyadicScale (max n m+k) ≤
      gridTubeCost (Fintype.card ι) c (L * (2*L) / g) (8 * L^2 / g) := by
  have hL' : 0 ≤ L := by linarith
  refine grid_tube_scale_bound hc 0 (max n m+k) (by positivity) (by positivity) (-y)
    (normalize (y-z)) (norm_normalize_le_one _) J ?_
  intro j hj
  rw [zero_add, show dyadicScale 0 = 1 by simp [dyadicScale], mul_one]
  let a := dyadicGridCenter c (max n m + k) j
  obtain ⟨s,hy,hz⟩ := h j hj
  have hM : ‖y-z‖ ≤ 2*L := by
    rw [← add_sub_add_right_eq_sub y z a, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hy hz)
  obtain ⟨t, ht, he⟩ := projective_parameter_tube i hg hw hy hM (s.near hc hsmall)
  refine ⟨t, ht, he.trans ?_⟩
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s.radial_product hc hsmall hL hy hz)
      (show 0 ≤ 2 * (4 * dyadicScale k) from by have := dyadicScale_pos k; positivity))
      hg.le).trans_eq ?_
  rw [dyadicScale_add_eq_mul]
  ring

end HighDimensionalNeumannPolya
