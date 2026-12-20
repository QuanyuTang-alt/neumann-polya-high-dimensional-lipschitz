module

public import HighDimensionalNeumannPolya.SupportedEndpointMoments

/-!
Joint polynomial weights in both endpoint shell arguments, both
regularizations and both directional coordinates. The actual
intersection has a dimension-independent Gaussian displacement bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def endpointPolynomialBase (ε : ℝ≥0) (e ξ : Point d) : ℝ :=
  1 + |shellX d 0 ξ| + regularization ε ξ + |⟪physicalMomentum ξ, e⟫_ℝ|

theorem endpointPolynomialBase_nonneg (ε : ℝ≥0) (e ξ : Point d) :
    0 ≤ endpointPolynomialBase ε e ξ :=
  add_nonneg (add_nonneg (add_nonneg zero_le_one (abs_nonneg _))
    (regularization_nonneg ε ξ)) (abs_nonneg _)

theorem fullFrequencyWeight_zero_on_support (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e ξ : Point d) (hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ) :
    fullFrequencyWeight ε N 0 t e ξ = endpointPolynomialBase ε e ξ ^ N := by
  have hX : 0 ≤ shellX d 0 ξ + t + regularization ε ξ := by
    unfold frozenXSymbol at hx
    unfold shellX
    rw [add_zero]
    linarith only [hx]
  rw [fullFrequencyWeight_eq, fullSupportedWeight, ite_eq_left hX,
    zero_mul, Real.exp_zero, mul_one]
  rfl

def frozenPolynomialOverlap (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e v : Point d) : Point d → ℝ :=
  (frozenSupportIntersection ε t v).indicator
    (fun ξ => (endpointPolynomialBase ε e ξ + endpointPolynomialBase ε e (ξ + v)) ^ N)

theorem continuous_endpointPolynomialBase (ε : ℝ≥0) (e : Point d) :
    Continuous (endpointPolynomialBase ε e) :=
  ((continuous_const.add (continuous_shellX d 0).abs).add
    (regularization_continuous ε)).add
      ((show Continuous (fun ξ : Point d => ⟪physicalMomentum ξ, e⟫_ℝ) from
        (by unfold physicalMomentum; fun_prop)).abs)

theorem measurable_frozenPolynomialOverlap (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e v : Point d) : Measurable (frozenPolynomialOverlap ε N t e v) :=
  (((continuous_endpointPolynomialBase ε e).add
    ((continuous_endpointPolynomialBase ε e).comp (continuous_id.add continuous_const))).pow N).measurable.indicator
      (measurableSet_frozenSupportIntersection ε t v)

theorem frozenPolynomialOverlap_nonneg (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e v ξ : Point d) : 0 ≤ frozenPolynomialOverlap ε N t e v ξ :=
  indicator_nonneg (fun y _ => pow_nonneg
    (add_nonneg (endpointPolynomialBase_nonneg ε e y)
      (endpointPolynomialBase_nonneg ε e (y + v))) N) _

theorem frozenPolynomialOverlap_le_endpoints (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e v ξ : Point d) :
    frozenPolynomialOverlap ε N t e v ξ ≤ (2 : ℝ) ^ (N - 1) *
      (frozenEndpointMoment ε N t e v ξ +
        frozenEndpointMoment ε N t e (-v) (ξ + v)) := by
  have hrev : ξ + v ∈ frozenSupportIntersection ε t (-v) ↔
      ξ ∈ frozenSupportIntersection ε t v := by
    change (0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v) ∧
      0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v + -v)) ↔ _
    rw [add_neg_cancel_right]
    exact and_comm
  by_cases hξ : ξ ∈ frozenSupportIntersection ε t v
  · rw [frozenPolynomialOverlap, indicator_of_mem hξ,
      frozenEndpointMoment, indicator_of_mem hξ,
      frozenEndpointMoment, indicator_of_mem (hrev.mpr hξ),
      fullFrequencyWeight_zero_on_support ε N t e ξ hξ.1,
      fullFrequencyWeight_zero_on_support ε N t e (ξ + v) hξ.2]
    exact add_pow_le (endpointPolynomialBase_nonneg ε e ξ)
      (endpointPolynomialBase_nonneg ε e (ξ + v)) N
  · rw [frozenPolynomialOverlap, indicator_of_notMem hξ]
    exact mul_nonneg (by positivity) (add_nonneg
      (frozenEndpointMoment_nonneg ε N t e v ξ)
      (frozenEndpointMoment_nonneg ε N t e (-v) (ξ + v)))

theorem integrable_frozenPolynomialOverlap (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e v : Point d) : Integrable (frozenPolynomialOverlap ε N t e v) := by
  apply (((integrable_frozenEndpointMoment ε N t hp e v).add
    ((integrable_frozenEndpointMoment ε N t hp e (-v)).comp_add_right v)).const_mul
      ((2 : ℝ) ^ (N - 1))).mono'
  · exact (measurable_frozenPolynomialOverlap ε N t e v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (frozenPolynomialOverlap_nonneg ε N t e v ξ)]
      exact frozenPolynomialOverlap_le_endpoints ε N t e v ξ

def frozenEndpointMassBound (ε : ℝ≥0) (N : ℕ) (T : ℝ) : ℝ :=
  fullRadialMassBound ε (2 * N) (fullWeightExponent ε) (fullWeightExponent ε)
    T (fullWeightExponent ε) +
  fullRadialMassBound ε 0 (fullWeightExponent ε) (fullWeightExponent ε)
    (T + 800 * (ε : ℝ) ^ 2) (fullWeightExponent ε) / 4

def frozenOverlapMassBound (ε : ℝ≥0) (N : ℕ) (T : ℝ) : ℝ :=
  (2 : ℝ) ^ (N - 1) * (2 * frozenEndpointMassBound ε N T)

theorem fullRadialMassBound_nonneg (ε : ℝ≥0) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (c t k : ℝ) : 0 ≤ fullRadialMassBound ε N δ c t k := by
  unfold fullRadialMassBound
  exact mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t)
    (add_nonneg (mul_nonneg (by norm_num) (sphereJointMomentBound_nonneg ε _ _))
      (mul_nonneg (mul_nonneg (negativeRadialEnvelopeConstant_nonneg ε t _ _ k)
        (Real.exp_pos _).le) (Real.sqrt_nonneg _)))

theorem frozenEndpointMassBound_nonneg (ε : ℝ≥0) (N : ℕ) (T : ℝ) :
    0 ≤ frozenEndpointMassBound ε N T :=
  add_nonneg (fullRadialMassBound_nonneg ε (2 * N) (fullWeightExponent_pos ε) _ _ _)
    (div_nonneg (fullRadialMassBound_nonneg ε 0 (fullWeightExponent_pos ε) _ _ _)
      (by norm_num))

theorem frozenOverlapMassBound_nonneg (ε : ℝ≥0) (N : ℕ) (T : ℝ) :
    0 ≤ frozenOverlapMassBound ε N T :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (frozenEndpointMassBound_nonneg ε N T))

theorem normalized_frozenPolynomialOverlap_le (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (v : Point d) :
    (∫ ξ : Point d, frozenPolynomialOverlap ε N t e v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        frozenOverlapMassBound ε N T *
          Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 32) := by
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  have hm := integral_mono (integrable_frozenPolynomialOverlap ε N t hp₀ e v)
    (((integrable_frozenEndpointMoment ε N t hp₀ e v).add
      ((integrable_frozenEndpointMoment ε N t hp₀ e (-v)).comp_add_right v)).const_mul
        ((2 : ℝ) ^ (N - 1))) (frozenPolynomialOverlap_le_endpoints ε N t e v)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add
    (integrable_frozenEndpointMoment ε N t hp₀ e v)
    ((integrable_frozenEndpointMoment ε N t hp₀ e (-v)).comp_add_right v),
    integral_add_right_eq_self] at hm
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hdiv := div_le_div_of_nonneg_right hm hw.le
  rw [mul_div_assoc, add_div] at hdiv
  have h₁ := normalized_frozenEndpointMoment_le hd ε N ht hT hp e he v
  have h₂ := normalized_frozenEndpointMoment_le hd ε N ht hT hp e he (-v)
  rw [momentumLength_neg] at h₂
  exact (hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : (0 : ℝ) ≤ 2 ^ (N - 1)))).trans_eq (by
      unfold frozenOverlapMassBound frozenEndpointMassBound
      ring)

theorem uniform_frozenPolynomialOverlap (ε : ℝ≥0) {T : ℝ} (_hT : 0 ≤ T) (N : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 → ∀ v : Point d,
        (∫ ξ : Point d, frozenPolynomialOverlap ε N t e v ξ) /
          weyl d 1 ((d : ℝ) / 2) ≤
            frozenOverlapMassBound ε N T *
              Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 32) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd t ht htT e he v
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact normalized_frozenPolynomialOverlap_le hd4 ε N ht htT hp e he v

end HighDimensionalNeumannPolya
