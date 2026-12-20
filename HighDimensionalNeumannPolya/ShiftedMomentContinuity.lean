module

public import HighDimensionalNeumannPolya.ShiftedMomentBounds

/-! Joint continuity in the two parameters, first for the derivatives on a
single compact interval and then in the norm required by the trace bound. -/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace HighDimensionalNeumannPolya

variable {q T l h ε : ℝ}

theorem shiftedMoment_common_support (hq : 0 < q) (hT : q ≤ T)
    (hl : l ∈ Icc (1/2 : ℝ) 2) (hh : h ∈ Icc 0 1) {k : ℕ} (hk : 1 ≤ k) :
    tsupport (iteratedDeriv k (shiftedMoment q T l h)) ⊆ Icc (q^2 / 2) (momentRadius T 1) := by
  have hl₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hl.1
  refine (shiftedMoment_higher_support hq hT hl₀ hh.1 hk).trans (Icc_subset_Icc ?_ ?_)
  · rw [show q^2 / 2 = (1/2)*q^2 by ring]
    exact mul_le_mul hl.1 (pow_le_pow_left₀ hq.le (le_add_of_nonneg_right hh.1) 2)
      (sq_nonneg _) hl₀.le
  · have hT₀ := hq.trans_le hT
    exact mul_le_mul hl.2 (pow_le_pow_left₀ (add_nonneg (by positivity) hh.1)
      (add_le_add le_rfl hh.2) 2) (sq_nonneg _) (by norm_num)

theorem shiftedMoment_deriv_continuity (hq : 0 < q) (hT : q ≤ T) (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l h : ℝ, l ∈ Icc (1/2 : ℝ) 2 → h ∈ Icc 0 1 →
      |l - 1| ≤ δ → h ≤ δ → ∀ y : ℝ,
        ‖iteratedDeriv k (shiftedMoment q T l h) y -
          iteratedDeriv k (cappedMoment q T) y‖ ≤ ε := by
  obtain ⟨F, hf, he⟩ := shiftedRootTest_jet (momentPrimitive_smooth hq hT) k
  let S := (Icc (1/2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (q^2/2) (momentRadius T 1)
  let A := fun z : (ℝ × ℝ) × ℝ => F (shiftedRootCoordinates z.1.1 z.1.2 z.2)
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hc : ContinuousOn A S := by
    intro z hz
    have hl : 0 < z.1.1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hz.1.1.1
    have hy : 0 < z.2 := lt_of_lt_of_le (by positivity : 0 < q^2/2) hz.2.1
    have hr := Real.sqrt_pos.mpr (div_pos hy hl)
    apply ContinuousAt.continuousWithinAt
    unfold A shiftedRootCoordinates
    have hfc := hf.continuous
    fun_prop (disch := positivity)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hs.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro l h hl hh hl' hh' y
  have hl₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hl.1
  have h1 : (1:ℝ) ∈ Icc (1/2 : ℝ) 2 := by norm_num
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  rw [← shiftedMoment_at_one hq hT]
  by_cases hy : y ∈ Icc (q^2/2) (momentRadius T 1)
  · have hy₀ : 0 < y := lt_of_lt_of_le (by positivity) hy.1
    simp only [shiftedMoment, he l h y hl₀ hy₀, he 1 0 y zero_lt_one hy₀, ← dist_eq_norm]
    apply hd ((l,h),y) ⟨⟨hl, hh⟩, hy⟩ ((1,0),y) ⟨⟨h1, h0⟩, hy⟩
    simp only [Prod.dist_eq, dist_self, max_le_iff, Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
    exact ⟨⟨hl', hh'⟩, hδ.le⟩
  · have hz (l h : ℝ) (hl : l ∈ Icc (1/2 : ℝ) 2) (hh : h ∈ Icc 0 1) :
        iteratedDeriv k (shiftedMoment q T l h) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun ht => hy (shiftedMoment_common_support hq hT hl hh hk ht)
    rw [hz l h hl hh, hz 1 0 h1 h0, sub_zero, norm_zero]
    exact hε.le

end HighDimensionalNeumannPolya
