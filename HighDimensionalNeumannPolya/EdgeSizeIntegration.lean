module

public import HighDimensionalNeumannPolya.EdgeInnerIntegral

/-! Uniform bounds for every displacement, including the large-radius tail. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def edgeSizeConstant (C : ℝ) (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * N) * (4 * C ^ 2)

theorem edgeSizeConstant_nonneg (C : ℝ) (N : ℕ) : 0 ≤ edgeSizeConstant C N := by
  unfold edgeSizeConstant
  positivity

theorem HasEdgeBounds.weighted_difference_sq_le_size {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) {x y : ℝ} (hx : 0 < x) (hy : y ≤ x) (N : ℕ) :
    (1 + max x 0 + max y 0) ^ (2 * N) * (f x - f y) ^ 2 ≤
      edgeSizeConstant C N * (1 + x) ^ (2 * N + 2 * M + 1) := by
  have hsize := h.difference_le_size hx hy
  have hsizesq := mul_self_le_mul_self (norm_nonneg _) hsize
  simp only [Real.norm_eq_abs, ← sq, sq_abs, mul_pow, Real.sq_sqrt hx.le] at hsizesq
  have hp : ((1 + x) ^ M) ^ 2 = (1 + x) ^ (2 * M) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hp] at hsizesq
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num] at hsizesq
  have hbase : 1 + max x 0 + max y 0 ≤ 2 * (1 + x) := by
    rw [max_eq_left hx.le]
    have hm : max y 0 ≤ x := max_le hy hx.le
    linarith only [hm]
  have hpow := pow_le_pow_left₀
    (by positivity : 0 ≤ 1 + max x 0 + max y 0) hbase (2 * N)
  calc
    _ ≤ (2 * (1 + x)) ^ (2 * N) * (4 * C ^ 2 * (1 + x) ^ (2 * M) * x) :=
      mul_le_mul hpow hsizesq (sq_nonneg _) (by positivity)
    _ ≤ (2 * (1 + x)) ^ (2 * N) *
        (4 * C ^ 2 * (1 + x) ^ (2 * M) * (1 + x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [edgeSizeConstant, mul_pow, pow_succ, pow_add]; ring

theorem orderedEdgeDifference_le_size {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (N : ℕ) (t : ℝ) (v ξ : Point d) :
    orderedEdgeDifference f N t v ξ ≤
      edgeSizeConstant C N * positiveShellProfile 0 (2 * N + 2 * M + 1) (shellX d t ξ) := by
  by_cases hx : 0 < shellX d t ξ ∧ shellX d t (ξ + v) ≤ shellX d t ξ
  · rw [orderedEdgeDifference, indicator_of_mem hx, positiveShellProfile,
      indicator_of_mem hx.1, sub_zero]
    exact h.weighted_difference_sq_le_size hx.1 hx.2 N
  · rw [orderedEdgeDifference, indicator_of_notMem hx]
    exact mul_nonneg (edgeSizeConstant_nonneg C N) (positiveShellProfile_nonneg _ _ _)

theorem integrable_orderedEdgeDifference_all {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (N : ℕ) (t : ℝ) (v : Point d) :
    Integrable (orderedEdgeDifference f N t v) := by
  apply ((integrable_positiveShellProfile (le_refl (0 : ℝ))
    (2 * N + 2 * M + 1)).const_mul (edgeSizeConstant C N)).mono'
  · exact (measurable_orderedEdgeDifference hf N t v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (orderedEdgeDifference_nonneg f N t v ξ)]
      exact orderedEdgeDifference_le_size h N t v ξ

theorem integrable_weightedEdgeDifference_all {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (N : ℕ) (t : ℝ) (v : Point d) :
    Integrable (weightedEdgeDifference f N t v) := by
  apply ((integrable_orderedEdgeDifference_all h hf N t v).add
    ((integrable_orderedEdgeDifference_all h hf N t (-v)).comp_add_right v)).mono'
  · exact (measurable_weightedEdgeDifference hf N t v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedEdgeDifference_nonneg f N t v ξ)]
      exact weightedEdgeDifference_le_halves h N t v ξ

theorem normalized_orderedEdgeDifference_size_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (v : Point d) :
    (∫ ξ : Point d, orderedEdgeDifference f N t v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      edgeSizeConstant C N * (4 * polynomialExpConstant (2 * N + 2 * M + 1) *
        Real.exp t) := by
  have hm := integral_mono (integrable_orderedEdgeDifference_all h hf N t v)
    ((integrable_positiveShellProfile (le_refl (0 : ℝ)) (2 * N + 2 * M + 1)).const_mul
      (edgeSizeConstant C N)) (orderedEdgeDifference_le_size h N t v)
  rw [integral_const_mul] at hm
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) := (weyl_pos d (by norm_num) hp).le
  have hmn := div_le_div_of_nonneg_right hm hw
  have hrad : (∫ ξ : Point d,
      positiveShellProfile 0 (2 * N + 2 * M + 1) (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2) ≤
      4 * polynomialExpConstant (2 * N + 2 * M + 1) * Real.exp t := by
    simpa only [positiveShellProfile, sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      using normalized_shellTailMoment_le hd ht (le_refl (0 : ℝ)) (2 * N + 2 * M + 1)
  calc
    _ ≤ (edgeSizeConstant C N * ∫ ξ : Point d,
        positiveShellProfile 0 (2 * N + 2 * M + 1) (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2) := hmn
    _ = edgeSizeConstant C N * ((∫ ξ : Point d,
        positiveShellProfile 0 (2 * N + 2 * M + 1) (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrad (edgeSizeConstant_nonneg C N)

theorem normalized_weightedEdgeDifference_size_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (v : Point d) :
    (∫ ξ : Point d, weightedEdgeDifference f N t v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      edgeSizeConstant C N * (8 * polynomialExpConstant (2 * N + 2 * M + 1) *
        Real.exp t) := by
  have hi₁ := integrable_orderedEdgeDifference_all h hf N t v
  have hi₂ := integrable_orderedEdgeDifference_all h hf N t (-v)
  have hm := integral_mono (integrable_weightedEdgeDifference_all h hf N t v)
    (hi₁.add (hi₂.comp_add_right v)) (weightedEdgeDifference_le_halves h N t v)
  change (∫ ξ : Point d, weightedEdgeDifference f N t v ξ) ≤
    ∫ ξ : Point d, orderedEdgeDifference f N t v ξ +
      orderedEdgeDifference f N t (-v) (ξ + v) at hm
  rw [integral_add hi₁ (hi₂.comp_add_right v),
    integral_add_right_eq_self (orderedEdgeDifference f N t (-v)) v] at hm
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) := (weyl_pos d (by norm_num) hp).le
  have hmn := div_le_div_of_nonneg_right hm hw
  rw [add_div] at hmn
  have h₁ := normalized_orderedEdgeDifference_size_le h hf hd ht N v
  have h₂ := normalized_orderedEdgeDifference_size_le h hf hd ht N (-v)
  nlinarith only [hmn, h₁, h₂]

end HighDimensionalNeumannPolya
