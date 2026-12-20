module

public import HighDimensionalNeumannPolya.ShiftedMomentContinuity
public import HighDimensionalNeumannPolya.RegularizedMomentBound

/-! Uniform control of the relative traces of the translated tests. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

variable {q T ε : ℝ}

theorem shiftedMoment_difference_window (hq : 0 < q) (hT : q ≤ T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l h : ℝ, l ∈ Icc (1/2 : ℝ) 2 → 0 ≤ h →
      |l - 1| ≤ δ → h ≤ δ →
        SmoothMomentWindow (shiftedMoment q T l h - cappedMoment q T) (momentRadius T 1) ε := by
  choose δ hd he using fun k : Fin 4 =>
    shiftedMoment_deriv_continuity hq hT hε (k := k.val+1) (by omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨min 1 (δ i), lt_min zero_lt_one (hd i), ?_⟩
  intro l h hl hh hl' hh'
  have hl₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hl.1
  have hhi : h ∈ Icc (0 : ℝ) 1 := ⟨hh, hh'.trans (min_le_left _ _)⟩
  have hs := shiftedMoment_smooth hq hT hl₀ hh
  have hc := cappedMoment_smooth q T
  have hs' := hs.differentiable (by simp)
  have hc' := hc.differentiable (by simp)
  refine ⟨hs.sub hc, ?_, ?_, ?_⟩
  · filter_upwards [shiftedMoment_zero_nhds hq hT hl₀ hh,
      cappedMoment_zero_nhds hq (hq.trans_le hT)] with y hy hy'
    rw [Pi.sub_apply, hy, hy', sub_zero]
  · have hp (l h : ℝ) (hl : l ∈ Icc (1/2 : ℝ) 2) (hh : h ∈ Icc (0 : ℝ) 1) :
        tsupport (deriv (shiftedMoment q T l h)) ⊆ Icc (-(momentRadius T 1)) (momentRadius T 1) := by
      rw [← iteratedDeriv_one]
      exact (shiftedMoment_common_support hq hT hl hh le_rfl).trans
        (Icc_subset_Icc ((neg_nonpos.mpr (momentRadius_nonneg _ _)).trans (by positivity)) le_rfl)
    have hc₀ := hp 1 0 (by norm_num) (by norm_num)
    rw [shiftedMoment_at_one hq hT] at hc₀
    apply closure_minimal _ isClosed_Icc
    intro y hy
    by_contra hn
    exact hy (by
      rw [deriv_sub (hs' y) (hc' y),
        image_eq_zero_of_notMem_tsupport (fun ht => hn (hp l h hl hhi ht)),
        image_eq_zero_of_notMem_tsupport (fun ht => hn (hc₀ ht)), sub_zero])
  · intro k hk hk' x
    rw [iteratedDeriv_sub (hs.of_le (by simp)).contDiffAt (hc.of_le (by simp)).contDiffAt]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let r : Fin 4 := ⟨j, by omega⟩
    have hm := (min_le_right 1 (δ i)).trans (hi r (Finset.mem_univ _))
    exact he r l h hl hhi (hl'.trans hm) (hh'.trans hm) x

namespace NormalizedDomain

theorem regularized_shift_continuity (hq : 0 < q) (hT : q ≤ T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l h : ℝ, l ∈ Icc (1/2 : ℝ) 2 → 0 ≤ h →
      |l - 1| ≤ δ → h ≤ δ → ∀ X : NormalizedDomain, 4 ≤ X.d →
      ∀ (a : ℝ) (ha : 0 < a), |X.regularized ha (shiftedMoment q T l h) -
        X.regularized ha (cappedMoment q T)| ≤ ε * X.B := by
  let M := momentRadius T 1
  let K := momentHeatBound M
  have hK : 0 ≤ K := momentHeatBound_nonneg _
  have hd : 0 < K+1 := by positivity
  have hh' := div_pos hε hd
  obtain ⟨δ, hδ, he⟩ := shiftedMoment_difference_window hq hT hh'
  refine ⟨δ, hδ, ?_⟩
  intro l h hl hh hl' hh'' X hx a ha
  have hl₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hl.1
  have hu := X.regularized_window_le hx ha (momentRadius_nonneg _ _) hh'.le
    (he _ _ hl hh hl' hh'')
  rw [X.regularized_sub ha (shiftedMoment_smooth hq hT hl₀ hh).continuous
    (cappedMoment_smooth q T).continuous (shiftedMoment_zero_nhds hq hT hl₀ hh)
      (cappedMoment_zero_nhds hq (hq.trans_le hT))] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ X.B_pos.le)
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) :
    K ≤ K+1) hh'.le).trans_eq (mul_div_cancel₀ _ hd.ne')

theorem regularized_shift_growth (hq : 0 < q) (hT : q ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l h : ℝ, l ∈ Icc (1/2 : ℝ) 2 → 0 ≤ h →
      ∀ X : NormalizedDomain, 4 ≤ X.d → ∀ (a : ℝ) (ha : 0 < a),
        |X.regularized ha (shiftedMoment q T l h)| ≤ K * (1+h)^2 * X.B := by
  obtain ⟨C, hC, hc⟩ := shiftedMoment_window hq hT
  have hK := momentHeatConstant_nonneg
  refine ⟨momentHeatConstant * (1 + 2*(2*T+1)^2) * C, by positivity, ?_⟩
  intro l h hl hh X hd a ha
  refine (X.regularized_window_le hd ha (momentRadius_nonneg _ _) hC (hc _ _ hl hh)).trans
    (mul_le_mul_of_nonneg_right ?_ X.B_pos.le)
  have hT' := hq.trans_le hT
  have hm : 1 + momentRadius T h ≤ (1 + 2*(2*T+1)^2) * (1+h)^2 := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*T+h)
      (show 2*T+h ≤ (2*T+1)*(1+h) by nlinarith) 2
    rw [mul_pow] at hs
    unfold momentRadius
    nlinarith [sq_nonneg h]
  have hg := mul_le_mul_of_nonneg_left hm hK
  exact (mul_le_mul_of_nonneg_right ((momentHeatBound_le
    (momentRadius_nonneg _ _)).trans hg) hC).trans_eq (by ring)

end NormalizedDomain
end HighDimensionalNeumannPolya
