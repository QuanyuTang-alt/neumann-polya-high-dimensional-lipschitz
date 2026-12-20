module

public import HighDimensionalNeumannPolya.ShiftedCappedMoment

/-! Uniform derivative bounds for all nonnegative shifts. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

variable {q T l h : ℝ}

def momentRadius (T h : ℝ) := 2 * (2*T+h)^2

theorem momentRadius_nonneg (T h : ℝ) : 0 ≤ momentRadius T h := by
  unfold momentRadius
  positivity

theorem shiftedRootCoordinates_mem (hq : 0 < q) (hT : q ≤ T) (hl : 1/2 ≤ l) (hh : 0 ≤ h)
    {y : ℝ} (hy : y ∈ Icc (l*(q+h)^2) (l*(2*T+h)^2)) :
    shiftedRootCoordinates l h y ∈
      Icc q (2*T) ×ˢ Icc 0 q⁻¹ ×ˢ Icc (0:ℝ) 2 := by
  have hl₀ : 0 < l := by linarith
  have hlo : q+h ≤ Real.sqrt (y/l) := Real.le_sqrt_of_sq_le
    ((le_div_iff₀ hl₀).mpr ((mul_comm _ _).le.trans hy.1))
  have hhi : Real.sqrt (y/l) ≤ 2*T+h := by
    have hy' := hy.2
    have : 0 ≤ 2*T+h := by linarith
    exact Real.sqrt_le_iff.mpr ⟨this,
      (div_le_iff₀ hl₀).mpr (hy'.trans_eq (mul_comm _ _))⟩
  exact ⟨⟨le_sub_iff_add_le.mpr hlo, sub_le_iff_le_add.mpr hhi⟩,
    ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),
      one_div_le_one_div_of_le hq ((le_add_of_nonneg_right hh).trans hlo) |>
        (fun he => by rw [one_div, one_div] at he; exact he)⟩,
    inv_nonneg.mpr hl₀.le, by
      change l⁻¹ ≤ 2
      rw [← one_div, div_le_iff₀ hl₀]
      linarith⟩

theorem shiftedMoment_deriv_bound (hq : 0 < q) (hT : q ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l h : ℝ, 1/2 ≤ l → 0 ≤ h →
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ x, ‖iteratedDeriv k (shiftedMoment q T l h) x‖ ≤ K := by
  let S := Icc q (2*T) ×ˢ Icc 0 q⁻¹ ×ˢ Icc (0 : ℝ) 2
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  choose F hf he using fun k : Fin 5 =>
    shiftedRootTest_jet (momentPrimitive_smooth hq hT) k.val
  choose B hb using fun k => hs.exists_bound_of_continuousOn (hf k).continuous.continuousOn
  let K := ∑ i : Fin 5, |B i|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K, hK, ?_⟩
  intro l h hl hh k hk hk' x
  let i : Fin 5 := ⟨k, by omega⟩
  have hl₀ : 0 < l := by linarith
  by_cases hx : x ∈ Icc (l*(q+h)^2) (l*(2*T+h)^2)
  · have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    change ‖iteratedDeriv i.val (shiftedRootTest (momentPrimitive q T) l h) x‖ ≤ K
    rw [he i l h x hl₀ hx₀]
    have hm := shiftedRootCoordinates_mem hq hT hl hh hx
    exact (hb i _ hm).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx
        (shiftedMoment_higher_support hq hT hl₀ hh hk ht)), norm_zero]
    exact hK

theorem shiftedMoment_window (hq : 0 < q) (hT : q ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l h : ℝ, l ∈ Icc (1/2 : ℝ) 2 → 0 ≤ h →
      SmoothMomentWindow (shiftedMoment q T l h) (momentRadius T h) K := by
  obtain ⟨K, hK, hb⟩ := shiftedMoment_deriv_bound hq hT
  refine ⟨K, hK, ?_⟩
  rintro l h ⟨hl, hl'⟩ hh
  have hl₀ : 0 < l := by linarith
  refine ⟨shiftedMoment_smooth hq hT hl₀ hh, shiftedMoment_zero_nhds hq hT hl₀ hh,
    (shiftedMoment_deriv_support hq hT hl₀ hh).trans ?_, hb l h hl hh⟩
  exact Icc_subset_Icc ((neg_nonpos.mpr (momentRadius_nonneg _ _)).trans (by positivity))
    (mul_le_mul_of_nonneg_right hl' (sq_nonneg _))

end HighDimensionalNeumannPolya
