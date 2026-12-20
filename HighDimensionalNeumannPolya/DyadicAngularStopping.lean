module

public import HighDimensionalNeumannPolya.DyadicRadialStopping
public import HighDimensionalNeumannPolya.ProjectiveDirectionSeparation

/-!
Simultaneous relative refinement of two stopped endpoints and the finer
common parameter grid. Nonparallel and nonantiparallel actual directions
have a first angular stopping level. All four prescribed signs have
uniform lower bounds on the doubled parameter cell.
-/

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

def refinedGridMomentumCenter (c : ℝ) (n p k : ℕ) (y a : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ownDyadicGridCenter c (n + k) y + ownDyadicGridCenter c (p + k) a

omit [Fintype ι] in
theorem ownDyadicGridCenter_mem_full {c : ℝ} (hc : 0 < c) (n : ℕ)
    (x : EuclideanSpace ℝ ι) :
    x ∈ closedCoordinateCell (ownDyadicGridCenter c n x) (c * dyadicScale n) := by
  have hx := halfOpenCoordinateCell_subset_closed _ _ (mem_own_dyadicGridCell hc n x)
  intro i
  exact (hx i).trans (by
    change c * dyadicScale n / 2 ≤ c * dyadicScale n
    nlinarith [mul_pos hc (dyadicScale_pos n)])

theorem refinedGridMomentumCenter_error {c : ℝ} (hc : 0 < c)
    (n p k : ℕ) (hnp : n ≤ p) (y a : EuclideanSpace ℝ ι) :
    ‖y + a - refinedGridMomentumCenter c n p k y a‖ ≤
      Real.sqrt (Fintype.card ι) * c * (dyadicScale n * dyadicScale k) := by
  have h₁ := own_dyadicGridCenter_error hc (n + k) y
  have h₂ := own_dyadicGridCenter_error hc (p + k) a
  have hscale := dyadicScale_antitone (Nat.add_le_add_right hnp k)
  have hwidth := mul_le_mul_of_nonneg_left hscale hc.le
  have hrad := mul_le_mul_of_nonneg_left (show c * dyadicScale (p + k) / 2 ≤
    c * dyadicScale (n + k) / 2 by linarith)
      (Real.sqrt_nonneg (Fintype.card ι : ℝ))
  have he : y + a - refinedGridMomentumCenter c n p k y a =
      (y - ownDyadicGridCenter c (n + k) y) +
        (a - ownDyadicGridCenter c (p + k) a) := by
    unfold refinedGridMomentumCenter
    abel
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add h₁ (h₂.trans hrad)).trans_eq (by rw [dyadicScale_add_eq_mul]; ring))

theorem refinedGridMomentumCenter_radial_lower {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n p k : ℕ} (hnp : n ≤ p) {y a : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) :
    99 * dyadicScale n / 100 ≤ ‖refinedGridMomentumCenter c n p k y a‖ := by
  have hb := refinedGridMomentumCenter_error hc n p k hnp y a
  have hrad := radialGridStopsAt_radial_lower_sharp hc hsmall hn
  have hmul := mul_le_mul_of_nonneg_right hsmall
    (mul_pos (dyadicScale_pos n) (dyadicScale_pos k)).le
  have hu := mul_le_mul_of_nonneg_left (dyadicScale_le_one k) (dyadicScale_pos n).le
  have hnorm := norm_sub_norm_le (y + a) (refinedGridMomentumCenter c n p k y a)
  have he : ‖y + a - refinedGridMomentumCenter c n p k y a‖ ≤ dyadicScale n / 20000 :=
    (hb.trans hmul).trans (by nlinarith only [hu])
  linarith [dyadicScale_pos n]

theorem refinedGridMomentumCenter_enlarged_error {c : ℝ} (hc : 0 < c)
    {n p k : ℕ} (hnp : n ≤ p) {y a a' : EuclideanSpace ℝ ι}
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (p + k) a)
      (c * dyadicScale (p + k))) :
    ‖y + a' - refinedGridMomentumCenter c n p k y a‖ ≤
      (3 / 2) * (Real.sqrt (Fintype.card ι) * c) *
        (dyadicScale n * dyadicScale k) := by
  have h₁ := own_dyadicGridCenter_error hc (n + k) y
  have h₂ := closedCoordinateCell_norm_sub_le
    (mul_pos hc (dyadicScale_pos (p + k))).le ha'
  have hscale := dyadicScale_antitone (Nat.add_le_add_right hnp k)
  have hwidth := mul_le_mul_of_nonneg_left hscale hc.le
  have hrad := mul_le_mul_of_nonneg_left hwidth
    (Real.sqrt_nonneg (Fintype.card ι : ℝ))
  have he : y + a' - refinedGridMomentumCenter c n p k y a =
      (y - ownDyadicGridCenter c (n + k) y) +
        (a' - ownDyadicGridCenter c (p + k) a) := by
    unfold refinedGridMomentumCenter
    abel
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add h₁ (h₂.trans hrad)).trans_eq (by rw [dyadicScale_add_eq_mul]; ring))

theorem refinedGridMomentumCenter_enlarged_error_small {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n p k : ℕ} (hnp : n ≤ p) {y a a' : EuclideanSpace ℝ ι}
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (p + k) a)
      (c * dyadicScale (p + k))) :
    ‖y + a' - refinedGridMomentumCenter c n p k y a‖ ≤
      dyadicScale n * dyadicScale k / 10000 := by
  have hb := refinedGridMomentumCenter_enlarged_error hc hnp (y := y) ha'
  have hs := mul_le_mul_of_nonneg_right hsmall
    (mul_pos (dyadicScale_pos n) (dyadicScale_pos k)).le
  calc
    _ ≤ _ := hb
    _ = (3 / 2) * ((Real.sqrt (Fintype.card ι) * c) *
        (dyadicScale n * dyadicScale k)) := by ring
    _ ≤ (3 / 2) * ((1 / 20000) * (dyadicScale n * dyadicScale k)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ _ := by nlinarith [mul_pos (dyadicScale_pos n) (dyadicScale_pos k)]

theorem refinedGridMomentumCenter_stability {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n p k : ℕ} (hnp : n ≤ p) {y a a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a)
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (p + k) a)
      (c * dyadicScale (p + k))) :
    98 * dyadicScale n / 100 ≤ ‖y + a'‖ ∧
      ‖NormedSpace.normalize (y + a') -
        NormedSpace.normalize (refinedGridMomentumCenter c n p k y a)‖ ≤
          dyadicScale k / 1000 := by
  exact enlargedMomentumCell_stability (dyadicScale_pos n) (dyadicScale_pos k)
    (dyadicScale_le_one k) (refinedGridMomentumCenter_radial_lower hc hsmall hnp hn)
    (refinedGridMomentumCenter_enlarged_error_small hc hsmall hnp ha')

def pairGridSeparation (c : ℝ) (n m k : ℕ) (y z a : EuclideanSpace ℝ ι) : ℝ :=
  projectiveDirectionSeparation
    (NormedSpace.normalize (refinedGridMomentumCenter c n (max n m) k y a))
    (NormedSpace.normalize (refinedGridMomentumCenter c m (max n m) k z a))

def pairGridStopsAt (c : ℝ) (n m k : ℕ) (y z a : EuclideanSpace ℝ ι) : Prop :=
  dyadicScale k ≤ pairGridSeparation c n m k y z a ∧
    ∀ l < k, pairGridSeparation c n m l y z a < dyadicScale l

def firstPairGridLevel (c : ℝ) (n m : ℕ) (y z a : EuclideanSpace ℝ ι) : ℕ := by
  classical
  exact if h : ∃ k, dyadicScale k ≤ pairGridSeparation c n m k y z a
    then Nat.find h else 0

theorem pairGridSeparation_actual_perturb_le {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n m k : ℕ} {y z a : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a) :
    projectiveDirectionSeparation (NormedSpace.normalize (y + a))
      (NormedSpace.normalize (z + a)) ≤ pairGridSeparation c n m k y z a +
        2 * dyadicScale k / 1000 := by
  have h₁ := refinedGridMomentumCenter_stability hc hsmall (le_max_left n m) hn
    (ownDyadicGridCenter_mem_full hc (max n m + k) a)
  have h₂ := refinedGridMomentumCenter_stability hc hsmall (le_max_right n m) hm
    (ownDyadicGridCenter_mem_full hc (max n m + k) a)
  have hb := projectiveDirectionSeparation_perturb_le
    (NormedSpace.normalize (y + a)) (NormedSpace.normalize (z + a))
    (NormedSpace.normalize (refinedGridMomentumCenter c n (max n m) k y a))
    (NormedSpace.normalize (refinedGridMomentumCenter c m (max n m) k z a))
  change _ ≤ pairGridSeparation c n m k y z a + _ + _ at hb
  linarith [h₁.2, h₂.2]

theorem exists_pairGridStopping {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n m : ℕ} {y z a : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hsep : 0 < projectiveDirectionSeparation (NormedSpace.normalize (y + a))
      (NormedSpace.normalize (z + a))) :
    ∃ k, dyadicScale k ≤ pairGridSeparation c n m k y z a := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (tendsto_dyadicScale_zero.eventually (gt_mem_nhds
      (half_pos hsep)))
  have hθ := hk k le_rfl
  have hb := pairGridSeparation_actual_perturb_le hc hsmall (k := k) hn hm
  exact ⟨k, by nlinarith [dyadicScale_pos k]⟩

theorem firstPairGridLevel_stops {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n m : ℕ} {y z a : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hsep : 0 < projectiveDirectionSeparation (NormedSpace.normalize (y + a))
      (NormedSpace.normalize (z + a))) :
    pairGridStopsAt c n m (firstPairGridLevel c n m y z a) y z a := by
  classical
  have hex := exists_pairGridStopping hc hsmall hn hm hsep
  unfold firstPairGridLevel
  rw [dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun l hl => lt_of_not_ge (Nat.find_min hex hl)⟩

theorem pairGridStopsAt_unique {c : ℝ} {n m k l : ℕ} {y z a : EuclideanSpace ℝ ι}
    (hk : pairGridStopsAt c n m k y z a) (hl : pairGridStopsAt c n m l y z a) :
    k = l := by
  apply le_antisymm <;> apply Nat.le_of_not_gt
  · intro hlt
    exact (hk.2 l hlt).not_ge hl.1
  · intro hlt
    exact (hl.2 k hlt).not_ge hk.1

theorem pairGridStopsAt_signed_lower {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    {n m k : ℕ} {y z a a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hk : pairGridStopsAt c n m k y z a)
    (ha' : a' ∈ closedCoordinateCell (ownDyadicGridCenter c (max n m + k) a)
      (c * dyadicScale (max n m + k)))
    (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    (98 * dyadicScale (max n m + k) / 400) ≤
      σ * ⟪signedBisector σ τ
        (NormedSpace.normalize (refinedGridMomentumCenter c n (max n m) k y a))
        (NormedSpace.normalize (refinedGridMomentumCenter c m (max n m) k z a)),
        y + a'⟫_ℝ ∧
    (98 * dyadicScale (max n m + k) / 400) ≤
      τ * ⟪signedBisector σ τ
        (NormedSpace.normalize (refinedGridMomentumCenter c n (max n m) k y a))
        (NormedSpace.normalize (refinedGridMomentumCenter c m (max n m) k z a)),
        z + a'⟫_ℝ := by
  have hb := enlargedMomentumPair_signed_lower (dyadicScale_pos n) (dyadicScale_pos m)
    (dyadicScale_pos k) (dyadicScale_le_one k)
    (refinedGridMomentumCenter_radial_lower hc hsmall (le_max_left n m) hn)
    (refinedGridMomentumCenter_radial_lower hc hsmall (le_max_right n m) hm)
    (refinedGridMomentumCenter_enlarged_error_small hc hsmall (le_max_left n m) ha')
    (refinedGridMomentumCenter_enlarged_error_small hc hsmall (le_max_right n m) ha')
    hk.1 σ τ hσ hτ
  have he : 98 * dyadicScale (max n m + k) / 400 =
      98 * min (dyadicScale n) (dyadicScale m) * dyadicScale k / 400 := by
    rw [dyadicScale_add_eq_mul, dyadicScale_max]
    ring
  simpa only [he] using hb

end HighDimensionalNeumannPolya
