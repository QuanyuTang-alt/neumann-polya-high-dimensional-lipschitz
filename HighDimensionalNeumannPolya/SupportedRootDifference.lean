module

public import HighDimensionalNeumannPolya.SupportedRootDerivatives

/-!
Actual two-point differences of the source square-root multiplier.
For small physical displacement the normalized squared difference is
O(|v|²), uniformly in direction, time, and dimension. Neither endpoint
is discarded: the support union is retained in the pointwise estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem exists_physicalDisplacementDirection (hd : 0 < d) (v : Point d) :
    ∃ e : Point d, ‖e‖ = 1 ∧ physicalMomentum v = momentumLength v • e := by
  by_cases hv : v = 0
  · subst v
    let e := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
    refine ⟨e, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one _, ?_⟩
    simp only [physicalMomentum, smul_zero, momentumLength, norm_zero, mul_zero, zero_smul]
  have hq : 0 < momentumLength v := mul_pos (by positivity) (norm_pos_iff.mpr hv)
  refine ⟨(momentumLength v)⁻¹ • physicalMomentum v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), norm_physicalMomentum]
    change (momentumLength v)⁻¹ * momentumLength v = 1
    exact inv_mul_cancel₀ hq.ne'
  · rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

theorem frozenXSymbol_sub_le_direction (ε : ℝ≥0) (p t : ℝ)
    (ξ v e : Point d) (he : ‖e‖ = 1)
    (hv : physicalMomentum v = momentumLength v • e) (hq : momentumLength v ≤ 1) :
    |frozenXSymbol ε p t ξ - frozenXSymbol ε p t (ξ + v)| ≤
      momentumLength v * (40 * ε + 1 + 2 * |⟪physicalMomentum ξ, e⟫_ℝ|) := by
  have hadd : physicalMomentum (ξ + v) = physicalMomentum ξ + physicalMomentum v := by
    exact smul_add _ _ _
  have hsub : ξ - (ξ + v) = -v := by abel
  have hneg : physicalMomentum (-v) = -physicalMomentum v := smul_neg _ _
  have hg := regularization_sub_le ε ξ (ξ + v)
  rw [hsub, hneg, norm_neg, norm_physicalMomentum] at hg
  change |regularization ε ξ - regularization ε (ξ + v)| ≤ 40 * ε * momentumLength v at hg
  have heq : frozenXSymbol ε p t ξ - frozenXSymbol ε p t (ξ + v) =
      regularization ε ξ - regularization ε (ξ + v) +
        2 * momentumLength v * ⟪physicalMomentum ξ, e⟫_ℝ + momentumLength v ^ 2 := by
    rw [frozenXSymbol, frozenXSymbol, hadd, norm_add_sq_real, hv,
      real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (momentumLength_nonneg v)]
    ring
  have hq2 : momentumLength v ^ 2 ≤ momentumLength v := by
    nlinarith only [momentumLength_nonneg v, hq]
  rw [heq]
  calc
    _ ≤ |regularization ε ξ - regularization ε (ξ + v)| +
        |2 * momentumLength v * ⟪physicalMomentum ξ, e⟫_ℝ| +
          |momentumLength v ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 40 * ε * momentumLength v +
        2 * momentumLength v * |⟪physicalMomentum ξ, e⟫_ℝ| + momentumLength v :=
      add_le_add (add_le_add hg (by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (momentumLength_nonneg v))]))
          (by rw [abs_of_nonneg (sq_nonneg _)]; exact hq2)
    _ = _ := by ring

def rootDifferenceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) : ℝ :=
  (FrozenTrial.rootDerivativeBound a ha : ℝ) ^ 2 * (40 * ε + 3) ^ 2

theorem rootDifferenceConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    0 ≤ rootDifferenceConstant ε a ha :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem frozenRoot_difference_supported_small (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (ξ v e : Point d) (he : ‖e‖ = 1)
    (hv : physicalMomentum v = momentumLength v • e) (hq : momentumLength v ≤ 1)
    (hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ) :
    (frozenRootSymbol ε a t ξ - frozenRootSymbol ε a t (ξ + v)) ^ 2 ≤
      rootDifferenceConstant ε a ha * momentumLength v ^ 2 *
        fullFrequencyWeight ε 2 0 t e ξ := by
  have hk := (FrozenTrial.cutoffRoot_lipschitz ha).dist_le_mul
    (frozenXSymbol ε ((d : ℝ) / 2) t ξ)
      (frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v))
  simp only [Real.dist_eq] at hk
  change |frozenRootSymbol ε a t ξ - frozenRootSymbol ε a t (ξ + v)| ≤
    FrozenTrial.rootDerivativeBound a ha *
      |frozenXSymbol ε ((d : ℝ) / 2) t ξ - frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v)| at hk
  have hb := endpointPolynomialBase_one_le ε e ξ
  have hz : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ endpointPolynomialBase ε e ξ := by
    unfold endpointPolynomialBase
    linarith only [abs_nonneg (shellX d 0 ξ), regularization_nonneg ε ξ]
  have hc : 40 * ε + 1 + 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ≤
      (40 * ε + 3) * endpointPolynomialBase ε e ξ := by
    have hε := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 40 * (ε : ℝ) + 1)
    nlinarith only [hε, hz]
  have hpoint := hk.trans (mul_le_mul_of_nonneg_left
    ((frozenXSymbol_sub_le_direction ε ((d : ℝ) / 2) t ξ v e he hv hq).trans
      (mul_le_mul_of_nonneg_left hc (momentumLength_nonneg v)))
    (FrozenTrial.rootDerivativeBound a ha).coe_nonneg)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hpoint 2
  rw [sq_abs] at hs
  rw [fullFrequencyWeight_zero_on_support ε 2 t e ξ hx]
  exact hs.trans_eq (by unfold rootDifferenceConstant; ring)

theorem fullFrequencyWeight_neg_direction (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e ξ : Point d) :
    fullFrequencyWeight ε N c t (-e) ξ = fullFrequencyWeight ε N c t e ξ := by
  simp only [fullFrequencyWeight_eq, fullSupportedWeight, inner_neg_right, abs_neg]

theorem frozenRoot_difference_small (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (ξ v e : Point d) (he : ‖e‖ = 1)
    (hv : physicalMomentum v = momentumLength v • e) (hq : momentumLength v ≤ 1) :
    (frozenRootSymbol ε a t ξ - frozenRootSymbol ε a t (ξ + v)) ^ 2 ≤
      rootDifferenceConstant ε a ha * momentumLength v ^ 2 *
        (fullFrequencyWeight ε 2 0 t e ξ + fullFrequencyWeight ε 2 0 t e (ξ + v)) := by
  have hC : 0 ≤ rootDifferenceConstant ε a ha * momentumLength v ^ 2 :=
    mul_nonneg (rootDifferenceConstant_nonneg ε ha) (sq_nonneg _)
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · exact (frozenRoot_difference_supported_small ε ha t ξ v e he hv hq hx).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (fullFrequencyWeight_nonneg ε 2 0 t e (ξ + v))) hC)
  by_cases hη : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v)
  · have hvneg : physicalMomentum (-v) = momentumLength (-v) • (-e) := by
      rw [momentumLength_neg, physicalMomentum, smul_neg, ← physicalMomentum, hv, smul_neg]
    have h := frozenRoot_difference_supported_small ε ha t (ξ + v) (-v) (-e)
      (by rw [norm_neg]; exact he) hvneg (by rwa [momentumLength_neg]) hη
    rw [add_neg_cancel_right, fullFrequencyWeight_neg_direction, momentumLength_neg,
      show (frozenRootSymbol ε a t (ξ + v) - frozenRootSymbol ε a t ξ) ^ 2 =
        (frozenRootSymbol ε a t ξ - frozenRootSymbol ε a t (ξ + v)) ^ 2 by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (fullFrequencyWeight_nonneg ε 2 0 t e ξ)) hC)
  · rw [frozenRootSymbol_zero ha ε t ξ (lt_of_not_ge hx),
      frozenRootSymbol_zero ha ε t (ξ + v) (lt_of_not_ge hη), sub_self,
      zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hC (add_nonneg
      (fullFrequencyWeight_nonneg ε 2 0 t e ξ)
      (fullFrequencyWeight_nonneg ε 2 0 t e (ξ + v)))

def frozenRootDifference (ε : ℝ≥0) (a t : ℝ) (v ξ : Point d) : ℝ :=
  (frozenRootSymbol ε a t ξ - frozenRootSymbol ε a t (ξ + v)) ^ 2

theorem frozenRootDifference_nonneg (ε : ℝ≥0) (a t : ℝ) (v ξ : Point d) :
    0 ≤ frozenRootDifference ε a t v ξ := sq_nonneg _

theorem normalized_frozenRootDifference_small_le (hd : 4 ≤ d) (ε : ℝ≥0)
    {a t T : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (v : Point d) (hq : momentumLength v ≤ 1) :
    (∫ ξ : Point d, frozenRootDifference ε a t v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      2 * rootDifferenceConstant ε a ha * momentumLength v ^ 2 *
        fullRadialMassBound ε 2 (fullWeightExponent ε) (fullWeightExponent ε) T
          (fullWeightExponent ε) := by
  obtain ⟨e, he, hv⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) v
  have hC : 0 ≤ rootDifferenceConstant ε a ha * momentumLength v ^ 2 :=
    mul_nonneg (rootDifferenceConstant_nonneg ε ha) (sq_nonneg _)
  have hi := ((integrable_fullFrequencyWeight ε 2 0 t hp e).add
    ((integrable_fullFrequencyWeight ε 2 0 t hp e).comp_add_right v)).const_mul
      (rootDifferenceConstant ε a ha * momentumLength v ^ 2)
  have hcont : Continuous (frozenRootSymbol (d := d) ε a t) :=
    (FrozenTrial.cutoffRoot_continuous a).comp (frozenXSymbol_continuous ε _ t)
  have hdiff : Integrable (frozenRootDifference ε a t v) := by
    apply hi.mono'
    · exact ((hcont.sub (hcont.comp (continuous_id.add continuous_const))).pow 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact frozenRoot_difference_small ε ha t ξ v e he hv hq
  have hm := integral_mono hdiff hi (frozenRoot_difference_small ε ha t · v e he hv hq)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add (integrable_fullFrequencyWeight ε 2 0 t hp e)
    ((integrable_fullFrequencyWeight ε 2 0 t hp e).comp_add_right v),
    integral_add_right_eq_self] at hm
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hdiv := div_le_div_of_nonneg_right hm hW.le
  rw [mul_div_assoc, add_div] at hdiv
  have hb := normalized_fullFrequencyWeight_zero_le hd ε 2 ht htT hp e he
  exact (hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add hb hb) hC)).trans_eq (by ring)

end HighDimensionalNeumannPolya
