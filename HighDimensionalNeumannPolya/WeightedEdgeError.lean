module

public import HighDimensionalNeumannPolya.WeightedEdgeProfiles

/-!
Small supremum errors give a small weighted tail. Together with the
indicator-specific small-displacement estimate this proves relative
regularization continuity, without fixing a domain or a dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def edgeUniformConstant (B : ℝ) (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * N) * (4 * B ^ 2)

theorem edgeUniformConstant_nonneg (B : ℝ) (N : ℕ) :
    0 ≤ edgeUniformConstant B N := by
  unfold edgeUniformConstant
  positivity

theorem weighted_difference_sq_le_uniform {f : ℝ → ℝ} {B x y : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ B) (hx : 0 < x) (hy : y ≤ x) (N : ℕ) :
    (1 + max x 0 + max y 0) ^ (2 * N) * (f x - f y) ^ 2 ≤
      edgeUniformConstant B N * (1 + x) ^ (2 * N) := by
  have hs : ‖f x - f y‖ ≤ 2 * B :=
    (norm_sub_le (f x) (f y)).trans (by linarith only [hf x, hf y])
  have hs₂ := mul_self_le_mul_self (norm_nonneg _) hs
  simp only [Real.norm_eq_abs, ← sq, sq_abs] at hs₂
  have hb : 1 + max x 0 + max y 0 ≤ 2 * (1 + x) := by
    rw [max_eq_left hx.le]
    have hm : max y 0 ≤ x := max_le hy hx.le
    linarith only [hm]
  have hp := pow_le_pow_left₀
    (by positivity : 0 ≤ 1 + max x 0 + max y 0) hb (2 * N)
  calc
    _ ≤ (2 * (1 + x)) ^ (2 * N) * (2 * B) ^ 2 :=
      mul_le_mul hp hs₂ (sq_nonneg _) (by positivity)
    _ = _ := by unfold edgeUniformConstant; rw [mul_pow]; ring

theorem orderedEdgeDifference_le_uniform {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ B) (N : ℕ) (t : ℝ) (v ξ : Point d) :
    orderedEdgeDifference f N t v ξ ≤
      edgeUniformConstant B N * positiveShellProfile 0 (2 * N) (shellX d t ξ) := by
  by_cases hx : 0 < shellX d t ξ ∧ shellX d t (ξ + v) ≤ shellX d t ξ
  · rw [orderedEdgeDifference, indicator_of_mem hx, positiveShellProfile,
      indicator_of_mem hx.1, sub_zero]
    exact weighted_difference_sq_le_uniform hf hx.1 hx.2 N
  · rw [orderedEdgeDifference, indicator_of_notMem hx]
    exact mul_nonneg (edgeUniformConstant_nonneg B N) (positiveShellProfile_nonneg _ _ _)

theorem normalized_orderedEdgeDifference_uniform_le {f : ℝ → ℝ} {C B : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hB : ∀ z, ‖f z‖ ≤ B)
    (hd : 4 ≤ d) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (v : Point d) :
    (∫ ξ : Point d, orderedEdgeDifference f N t v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      edgeUniformConstant B N * (4 * polynomialExpConstant (2 * N) * Real.exp t) := by
  have hm := integral_mono (integrable_orderedEdgeDifference_all h hf N t v)
    ((integrable_positiveShellProfile (le_refl (0 : ℝ)) (2 * N)).const_mul
      (edgeUniformConstant B N)) (orderedEdgeDifference_le_uniform hB N t v)
  rw [integral_const_mul] at hm
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hw := (weyl_pos d (by norm_num : (0 : ℝ) < 1) hp).le
  have hmn := div_le_div_of_nonneg_right hm hw
  have hrad : (∫ ξ : Point d, positiveShellProfile 0 (2 * N) (shellX d t ξ)) /
      weyl d 1 ((d : ℝ) / 2) ≤ 4 * polynomialExpConstant (2 * N) * Real.exp t := by
    simpa only [positiveShellProfile, sub_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one] using
      normalized_shellTailMoment_le hd ht (le_refl (0 : ℝ)) (2 * N)
  calc
    _ ≤ (edgeUniformConstant B N * ∫ ξ : Point d,
        positiveShellProfile 0 (2 * N) (shellX d t ξ)) / weyl d 1 ((d : ℝ) / 2) := hmn
    _ = edgeUniformConstant B N * ((∫ ξ : Point d,
        positiveShellProfile 0 (2 * N) (shellX d t ξ)) / weyl d 1 ((d : ℝ) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrad (edgeUniformConstant_nonneg B N)

theorem weightedEdgeIntegral_uniform_le {f : ℝ → ℝ} {C B : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hB : ∀ z, ‖f z‖ ≤ B)
    (hd : 4 ≤ d) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (v : Point d) :
    weightedEdgeIntegral f N t v ≤
      edgeUniformConstant B N * (8 * polynomialExpConstant (2 * N) * Real.exp t) := by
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
  have hw := (weyl_pos d (by norm_num : (0 : ℝ) < 1) hp).le
  have hmn := div_le_div_of_nonneg_right hm hw
  rw [add_div] at hmn
  have h₁ := normalized_orderedEdgeDifference_uniform_le h hf hB hd ht N v
  have h₂ := normalized_orderedEdgeDifference_uniform_le h hf hB hd ht N (-v)
  change (∫ ξ : Point d, weightedEdgeDifference f N t v ξ) /
    weyl d 1 ((d : ℝ) / 2) ≤ _
  nlinarith only [hmn, h₁, h₂]

theorem integral_tailWeightedEdgeIntegral_uniform_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C B : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hB : ∀ z, ‖f z‖ ≤ B)
    (hd : 4 ≤ d) {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (N : ℕ) :
    (∫ v, tailWeightedEdgeIntegral f N t q v ∂indicatorSpectrum Ω hfinite) ≤
      (edgeUniformConstant B N * (8 * polynomialExpConstant (2 * N) * Real.exp t)) *
        (normalizedHeatLoss Ω hfinite (1 / 4) / tailHeatDeficit q) := by
  have hp := (polynomialExpConstant_pos (2 * N)).le
  have hC : 0 ≤ edgeUniformConstant B N *
      (8 * polynomialExpConstant (2 * N) * Real.exp t) :=
    mul_nonneg (edgeUniformConstant_nonneg B N)
      (by positivity)
  have hpoint (v : Point d) : tailWeightedEdgeIntegral f N t q v ≤
      (edgeUniformConstant B N * (8 * polynomialExpConstant (2 * N) * Real.exp t)) *
        spectrumTailProfile q v := by
    by_cases hv : q < momentumLength v
    · rw [tailWeightedEdgeIntegral, indicator_of_mem hv,
        spectrumTailProfile, indicator_of_mem hv, mul_one]
      exact weightedEdgeIntegral_uniform_le h hf hB hd ht N v
    · rw [tailWeightedEdgeIntegral, indicator_of_notMem hv,
        spectrumTailProfile, indicator_of_notMem hv, mul_zero]
  have hm := integral_mono (integrable_tailWeightedEdgeIntegral Ω hfinite hpos h hf hd ht N q)
    ((integrable_spectrumTailProfile Ω hfinite hpos q).const_mul
      (edgeUniformConstant B N * (8 * polynomialExpConstant (2 * N) * Real.exp t))) hpoint
  rw [integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (integral_spectrumTailProfile_le Ω hfinite hpos hq) hC)

theorem integral_profileDifference_relative_error_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t q a : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (N : ℕ) (b : EdgeKind) :
    (∫ v, weightedEdgeIntegral
      (fun x => regularizedEdgeProfile a b x - sharpEdgeProfile b x) N t v
        ∂indicatorSpectrum Ω hfinite) ≤
      (edgeWeightConstant
        (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b + edgeProfileConstant 1 b) N *
        (7920 * polynomialExpConstant (2 * N + 2 * edgeProfileDegree b) * Real.exp 1) *
        (q * Real.log (2 / q)) +
        (2048 * (2 : ℝ) ^ (2 * N) * polynomialExpConstant (2 * N) * Real.exp 1 /
          tailHeatDeficit q) * a) * normalizedHeatLoss Ω hfinite (1 / 4) := by
  let f := fun x => regularizedEdgeProfile a b x - sharpEdgeProfile b x
  have h := regularizedEdgeProfile_difference_bounds ha b
  have hf := ((continuous_regularizedEdgeProfile a b).sub
    (continuous_sharpEdgeProfile b)).measurable
  have heq : weightedEdgeIntegral (d := d) f N t =
      fun v => smallWeightedEdgeIntegral f N t q v + tailWeightedEdgeIntegral f N t q v :=
    funext (weightedEdgeIntegral_eq_split f N t q)
  change (∫ v, weightedEdgeIntegral f N t v ∂indicatorSpectrum Ω hfinite) ≤ _
  rw [heq, integral_add
    (integrable_smallWeightedEdgeIntegral Ω hfinite hpos h hf hd ht N q)
    (integrable_tailWeightedEdgeIntegral Ω hfinite hpos h hf hd ht N q)]
  have hs := integral_smallWeightedEdgeIntegral_le Ω hfinite hpos h hf hd ht ht1 hq hq1 N
  have hl := integral_tailWeightedEdgeIntegral_uniform_le Ω hfinite hpos h hf
    (regularizedEdgeProfile_error_le ha ha1 b) hd ht hq N
  have he := Real.exp_le_exp.mpr ht1
  have hα := normalizedHeatLoss_nonneg Ω hfinite (1 / 4)
  have hp₁ := (polynomialExpConstant_pos (2 * N + 2 * edgeProfileDegree b)).le
  have hp₂ := (polynomialExpConstant_pos (2 * N)).le
  have hlog : 0 ≤ q * Real.log (2 / q) := by
    apply mul_nonneg hq.le
    apply Real.log_nonneg
    exact (le_div_iff₀ hq).mpr (by linarith only [hq1])
  have hs' := mul_le_mul_of_nonneg_right he
    (mul_nonneg (edgeWeightConstant_nonneg
      (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b + edgeProfileConstant 1 b) N)
      (mul_nonneg (by positivity : 0 ≤ 7920 *
        polynomialExpConstant (2 * N + 2 * edgeProfileDegree b)) (mul_nonneg hlog hα)))
  have hl' := mul_le_mul_of_nonneg_right he
    (mul_nonneg (by positivity : 0 ≤ 2048 * (2 : ℝ) ^ (2 * N) *
      polynomialExpConstant (2 * N) * a) (div_nonneg hα (tailHeatDeficit_pos hq).le))
  have hsa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  unfold edgeUniformConstant at hl
  rw [mul_pow, hsa] at hl
  have hs'' : _ ≤ _ := hs.trans (by
    convert hs' using 1; ring)
  have hl'' : _ ≤ _ := hl.trans (by
    convert hl' using 1; ring)
  apply (add_le_add hs'' hl'').trans_eq
  field_simp

end HighDimensionalNeumannPolya
