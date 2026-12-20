module

public import HighDimensionalNeumannPolya.EdgeMomentum

/-!
The genuine weighted inner integral of two shell profiles. Both halves
of the pairs are retained; no dimension-dependent directional bound
is substituted for the angular moment.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def edgeWeightConstant (C : ℝ) (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * N) * (16 * C ^ 2)

theorem edgeWeightConstant_nonneg (C : ℝ) (N : ℕ) : 0 ≤ edgeWeightConstant C N := by
  unfold edgeWeightConstant
  positivity

def weightedEdgeDifference (f : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (v ξ : Point d) : ℝ :=
  (1 + max (shellX d t ξ) 0 + max (shellX d t (ξ + v)) 0) ^ (2 * N) *
    (f (shellX d t ξ) - f (shellX d t (ξ + v))) ^ 2

def orderedEdgeDifference (f : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (v : Point d) : Point d → ℝ :=
  {ξ | 0 < shellX d t ξ ∧ shellX d t (ξ + v) ≤ shellX d t ξ}.indicator
    (weightedEdgeDifference f N t v)

theorem weightedEdgeDifference_nonneg (f : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (v ξ : Point d) : 0 ≤ weightedEdgeDifference f N t v ξ := by
  unfold weightedEdgeDifference
  positivity

theorem orderedEdgeDifference_nonneg (f : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (v ξ : Point d) : 0 ≤ orderedEdgeDifference f N t v ξ :=
  indicator_nonneg (fun z _ => weightedEdgeDifference_nonneg f N t v z) ξ

theorem measurable_weightedEdgeDifference {f : ℝ → ℝ} (hf : Measurable f)
    (N : ℕ) (t : ℝ) (v : Point d) :
    Measurable (weightedEdgeDifference f N t v) := by
  unfold weightedEdgeDifference
  have hξ : Continuous (fun ξ : Point d => shellX d t (ξ + v)) :=
    (continuous_shellX d t).comp (continuous_id.add continuous_const)
  exact ((((measurable_const.add ((continuous_shellX d t).measurable.max measurable_const)).add
    (hξ.measurable.max measurable_const)).pow_const (2 * N))).mul
      (((hf.comp (continuous_shellX d t).measurable).sub (hf.comp hξ.measurable)).pow_const 2)

theorem measurable_orderedEdgeDifference {f : ℝ → ℝ} (hf : Measurable f)
    (N : ℕ) (t : ℝ) (v : Point d) :
    Measurable (orderedEdgeDifference f N t v) := by
  apply (measurable_weightedEdgeDifference hf N t v).indicator
  have hξ : Continuous (fun ξ : Point d => shellX d t (ξ + v)) :=
    (continuous_shellX d t).comp (continuous_id.add continuous_const)
  exact (isOpen_lt continuous_const (continuous_shellX d t)).measurableSet.inter
    (isClosed_le hξ (continuous_shellX d t)).measurableSet

theorem orderedEdgeDifference_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (N : ℕ) (t : ℝ) {v : Point d}
    (hv : 0 < momentumLength v) (hv1 : momentumLength v ≤ 1) (ξ : Point d) :
    orderedEdgeDifference f N t v ξ ≤
      edgeWeightConstant C N *
        ((8 * ⟪ComplexNeumann.physicalMomentum ξ, momentumDirection v⟫_ℝ ^ 2 + 2) *
          positiveEdgeProfile (momentumLength v) (2 * N + 2 * M) (shellX d t ξ)) := by
  by_cases hx : 0 < shellX d t ξ ∧ shellX d t (ξ + v) ≤ shellX d t ξ
  · rw [orderedEdgeDifference, indicator_of_mem hx, positiveEdgeProfile,
      indicator_of_mem hx.1]
    have hK := edgeWeightConstant_nonneg C N
    have hp : 0 ≤ (1 + shellX d t ξ) ^ (2 * N + 2 * M) :=
      pow_nonneg (by linarith only [hx.1]) _
    calc
      _ ≤ edgeWeightConstant C N * (1 + shellX d t ξ) ^ (2 * N + 2 * M) *
          edgeMinimum (shellX d t ξ - shellX d t (ξ + v)) (shellX d t ξ) :=
        h.weighted_difference_sq_le hx.1 hx.2 N
      _ ≤ edgeWeightConstant C N * (1 + shellX d t ξ) ^ (2 * N + 2 * M) *
          ((8 * ⟪ComplexNeumann.physicalMomentum ξ, momentumDirection v⟫_ℝ ^ 2 + 2) *
            edgeMinimum (momentumLength v) (shellX d t ξ)) :=
        mul_le_mul_of_nonneg_left (edgeMinimum_shellX_le t ξ hv hv1 hx.1)
          (mul_nonneg hK hp)
      _ = _ := by ring
  · rw [orderedEdgeDifference, indicator_of_notMem hx]
    exact mul_nonneg (edgeWeightConstant_nonneg C N)
      (mul_nonneg (by positivity) (positiveEdgeProfile_nonneg _ _ _))

theorem integrable_angular_edgeProfile {r : ℝ} (hr : 0 < r)
    (N : ℕ) (t : ℝ) (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ : Point d =>
      (8 * ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 + 2) *
        positiveEdgeProfile r N (shellX d t ξ)) := by
  have hi := integrable_shell_edgeProfile (d := d) hr N t
  have hid := integrable_shell_direction_edgeProfile hr N t e he
  convert (hid.const_mul 8).add (hi.const_mul 2) using 1
  ext ξ
  simp only [Pi.add_apply]
  ring

theorem integrable_orderedEdgeDifference {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (N : ℕ) (t : ℝ)
    {v : Point d} (hv : 0 < momentumLength v) (hv1 : momentumLength v ≤ 1) :
    Integrable (orderedEdgeDifference f N t v) := by
  apply ((integrable_angular_edgeProfile hv (2 * N + 2 * M) t
    (momentumDirection v) (norm_momentumDirection hv)).const_mul
      (edgeWeightConstant C N)).mono'
  · exact (measurable_orderedEdgeDifference hf N t v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (orderedEdgeDifference_nonneg f N t v ξ)]
      exact orderedEdgeDifference_le h N t hv hv1 ξ

theorem normalized_orderedEdgeDifference_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ)
    {v : Point d} (hv : 0 < momentumLength v) (hv1 : momentumLength v ≤ 1) :
    (∫ ξ : Point d, orderedEdgeDifference f N t v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      edgeWeightConstant C N * (110 * polynomialExpConstant (2 * N + 2 * M) *
        Real.exp t * momentumLength v ^ 2 * Real.log (2 / momentumLength v)) := by
  have hi := integrable_angular_edgeProfile hv (2 * N + 2 * M) t
    (momentumDirection v) (norm_momentumDirection hv)
  have hm := integral_mono (integrable_orderedEdgeDifference h hf N t hv hv1)
    (hi.const_mul (edgeWeightConstant C N)) (orderedEdgeDifference_le h N t hv hv1)
  rw [integral_const_mul] at hm
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) := (weyl_pos d (by norm_num) hp).le
  calc
    _ ≤ (edgeWeightConstant C N * (∫ ξ : Point d,
        (8 * ⟪ComplexNeumann.physicalMomentum ξ, momentumDirection v⟫_ℝ ^ 2 + 2) *
          positiveEdgeProfile (momentumLength v) (2 * N + 2 * M) (shellX d t ξ))) /
        weyl d 1 ((d : ℝ) / 2) := div_le_div_of_nonneg_right hm hw
    _ = edgeWeightConstant C N * ((∫ ξ : Point d,
        (8 * ⟪ComplexNeumann.physicalMomentum ξ, momentumDirection v⟫_ℝ ^ 2 + 2) *
          positiveEdgeProfile (momentumLength v) (2 * N + 2 * M) (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (normalized_angular_edgeIntegral_le hd hv hv1 ht ht1 (2 * N + 2 * M)
        (momentumDirection v) (norm_momentumDirection hv))
      (edgeWeightConstant_nonneg C N)

theorem momentumLength_neg (v : Point d) : momentumLength (-v) = momentumLength v := by
  simp only [momentumLength, norm_neg]

theorem weightedEdgeDifference_le_halves {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (N : ℕ) (t : ℝ) (v ξ : Point d) :
    weightedEdgeDifference f N t v ξ ≤ orderedEdgeDifference f N t v ξ +
      orderedEdgeDifference f N t (-v) (ξ + v) := by
  have hcancel : ξ + v + -v = ξ := add_neg_cancel_right ξ v
  have hswap : weightedEdgeDifference f N t (-v) (ξ + v) =
      weightedEdgeDifference f N t v ξ := by
    unfold weightedEdgeDifference
    rw [hcancel, add_right_comm (1 : ℝ)]
    congr 1
    ring
  by_cases hxy : shellX d t (ξ + v) ≤ shellX d t ξ
  · by_cases hx : 0 < shellX d t ξ
    · rw [orderedEdgeDifference, indicator_of_mem (show
        0 < shellX d t ξ ∧ shellX d t (ξ + v) ≤ shellX d t ξ from ⟨hx, hxy⟩)]
      exact le_add_of_nonneg_right (orderedEdgeDifference_nonneg f N t (-v) (ξ + v))
    · have hy : shellX d t (ξ + v) ≤ 0 := hxy.trans (le_of_not_gt hx)
      rw [weightedEdgeDifference, h.zero _ (le_of_not_gt hx), h.zero _ hy,
        sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact add_nonneg (orderedEdgeDifference_nonneg f N t v ξ)
        (orderedEdgeDifference_nonneg f N t (-v) (ξ + v))
  · by_cases hy : 0 < shellX d t (ξ + v)
    · have hmem : 0 < shellX d t (ξ + v) ∧
          shellX d t (ξ + v + -v) ≤ shellX d t (ξ + v) :=
        ⟨hy, by rw [hcancel]; exact (lt_of_not_ge hxy).le⟩
      have hsecond : orderedEdgeDifference f N t (-v) (ξ + v) =
          weightedEdgeDifference f N t v ξ := by
        rw [orderedEdgeDifference, indicator_of_mem hmem, hswap]
      rw [hsecond]
      exact le_add_of_nonneg_left (orderedEdgeDifference_nonneg f N t v ξ)
    · have hx : shellX d t ξ ≤ 0 :=
        (lt_of_not_ge hxy).le.trans (le_of_not_gt hy)
      rw [weightedEdgeDifference, h.zero _ hx, h.zero _ (le_of_not_gt hy),
        sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact add_nonneg (orderedEdgeDifference_nonneg f N t v ξ)
        (orderedEdgeDifference_nonneg f N t (-v) (ξ + v))

theorem integrable_weightedEdgeDifference {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (N : ℕ) (t : ℝ)
    {v : Point d} (hv : 0 < momentumLength v) (hv1 : momentumLength v ≤ 1) :
    Integrable (weightedEdgeDifference f N t v) := by
  have hv' : 0 < momentumLength (-v) := (momentumLength_neg v).symm ▸ hv
  have hv1' : momentumLength (-v) ≤ 1 := (momentumLength_neg v).symm ▸ hv1
  apply ((integrable_orderedEdgeDifference h hf N t hv hv1).add
    ((integrable_orderedEdgeDifference h hf N t hv' hv1').comp_add_right v)).mono'
  · exact (measurable_weightedEdgeDifference hf N t v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedEdgeDifference_nonneg f N t v ξ)]
      exact weightedEdgeDifference_le_halves h N t v ξ

theorem normalized_weightedEdgeDifference_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ)
    {v : Point d} (hv : 0 < momentumLength v) (hv1 : momentumLength v ≤ 1) :
    (∫ ξ : Point d, weightedEdgeDifference f N t v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      edgeWeightConstant C N * (220 * polynomialExpConstant (2 * N + 2 * M) *
        Real.exp t * momentumLength v ^ 2 * Real.log (2 / momentumLength v)) := by
  have hv' : 0 < momentumLength (-v) := (momentumLength_neg v).symm ▸ hv
  have hv1' : momentumLength (-v) ≤ 1 := (momentumLength_neg v).symm ▸ hv1
  have hi₁ := integrable_orderedEdgeDifference h hf N t hv hv1
  have hi₂ := integrable_orderedEdgeDifference h hf N t hv' hv1'
  have hm := integral_mono (integrable_weightedEdgeDifference h hf N t hv hv1)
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
  have h₁ := normalized_orderedEdgeDifference_le h hf hd ht ht1 N hv hv1
  have h₂ := normalized_orderedEdgeDifference_le h hf hd ht ht1 N hv' hv1'
  rw [momentumLength_neg] at h₂
  nlinarith only [hmn, h₁, h₂]

end HighDimensionalNeumannPolya
