module

public import HighDimensionalNeumannPolya.PolynomialWeightTails

/-!
Gaussian displacement decay of the actual two-endpoint regularized
support. The midpoint majorant is an actual integrable frequency weight;
translation invariance is used before taking normalized integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenSupportIntersection (ε : ℝ≥0) (t : ℝ) (v : Point d) : Set (Point d) :=
  {ξ | 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ ∧
    0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v)}

def frozenIntersectionIndicator (ε : ℝ≥0) (t : ℝ) (v : Point d) : Point d → ℝ :=
  (frozenSupportIntersection ε t v).indicator (fun _ => 1)

theorem measurableSet_frozenSupportIntersection (ε : ℝ≥0) (t : ℝ) (v : Point d) :
    MeasurableSet (frozenSupportIntersection ε t v) :=
  (measurableSet_le measurable_const (frozenXSymbol_continuous ε _ t).measurable).inter
    (measurableSet_le measurable_const
      ((frozenXSymbol_continuous ε _ t).comp (continuous_id.add continuous_const)).measurable)

theorem measurable_frozenIntersectionIndicator (ε : ℝ≥0) (t : ℝ) (v : Point d) :
    Measurable (frozenIntersectionIndicator ε t v) :=
  measurable_const.indicator (measurableSet_frozenSupportIntersection ε t v)

theorem frozenIntersectionIndicator_nonneg (ε : ℝ≥0) (t : ℝ) (v ξ : Point d) :
    0 ≤ frozenIntersectionIndicator ε t v ξ :=
  indicator_nonneg (fun _ _ => by norm_num) _

theorem frozenIntersectionIndicator_le_midpoint (ε : ℝ≥0) {η : ℝ}
    (hη : 0 ≤ η) (t : ℝ) (e v ξ : Point d) :
    frozenIntersectionIndicator ε t v ξ ≤
      fullFrequencyHighX ε 0 (η / 2) (t + 800 * (ε : ℝ) ^ 2)
        (momentumLength v ^ 2 / 8) e (ξ + (1 / 2 : ℝ) • v) := by
  by_cases hξ : ξ ∈ frozenSupportIntersection ε t v
  · have hmid := frozenX_midpoint_ge ε ((d : ℝ) / 2) t ξ v hξ.1 hξ.2
    have hR : 0 ≤ momentumLength v ^ 2 / 8 := by positivity
    have hx : 0 ≤ shellX d 0 (ξ + (1 / 2 : ℝ) • v) +
        (t + 800 * (ε : ℝ) ^ 2) +
        regularization ε (ξ + (1 / 2 : ℝ) • v) := by
      unfold frozenXSymbol at hmid
      unfold shellX
      rw [add_zero]
      linarith only [hmid, hR]
    rw [frozenIntersectionIndicator, indicator_of_mem hξ,
      fullFrequencyHighX, indicator_of_mem hmid, fullFrequencyWeight_eq,
      fullSupportedWeight, ite_eq_left hx, pow_zero, one_mul]
    exact Real.one_le_exp (mul_nonneg (div_nonneg hη (by norm_num))
      (add_nonneg hx (sq_nonneg _)))
  · rw [frozenIntersectionIndicator, indicator_of_notMem hξ]
    exact indicator_nonneg
      (fun y _ => fullFrequencyWeight_nonneg ε 0 (η / 2) _ e y) _

theorem integrable_frozenIntersectionIndicator (ε : ℝ≥0) (t : ℝ)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (v : Point d) :
    Integrable (frozenIntersectionIndicator ε t v) := by
  have hi := (integrable_fullFrequencyHighX ε 0 (fullWeightExponent ε / 2)
    (t + 800 * (ε : ℝ) ^ 2) (momentumLength v ^ 2 / 8) hp (0 : Point d)).comp_add_right
      ((1 / 2 : ℝ) • v)
  apply hi.mono'
  · exact (measurable_frozenIntersectionIndicator ε t v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (frozenIntersectionIndicator_nonneg ε t v ξ)]
      exact frozenIntersectionIndicator_le_midpoint ε (fullWeightExponent_pos ε).le
        t 0 v ξ

theorem normalized_frozenIntersection_le (hd : 4 ≤ d)
    (ε : ℝ≥0) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (v : Point d) :
    (∫ ξ : Point d, frozenIntersectionIndicator ε t v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 16) *
          fullRadialMassBound ε 0 (fullWeightExponent ε) (fullWeightExponent ε)
            (T + 800 * (ε : ℝ) ^ 2) (fullWeightExponent ε) := by
  have hi := (integrable_fullFrequencyHighX ε 0 (fullWeightExponent ε / 2)
    (t + 800 * (ε : ℝ) ^ 2) (momentumLength v ^ 2 / 8) hp e).comp_add_right
      ((1 / 2 : ℝ) • v)
  have hm := integral_mono (integrable_frozenIntersectionIndicator ε t hp v) hi
    (frozenIntersectionIndicator_le_midpoint ε (fullWeightExponent_pos ε).le t e v)
  rw [integral_add_right_eq_self] at hm
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  refine (div_le_div_of_nonneg_right hm hw.le).trans ?_
  have hb := normalized_fullFrequencyHighX_le hd ε 0
    (show 0 ≤ t + 800 * (ε : ℝ) ^ 2 by positivity)
    (add_le_add hT (le_refl (800 * (ε : ℝ) ^ 2))) hp e he (momentumLength v ^ 2 / 8)
  simpa only [show -fullWeightExponent ε * (momentumLength v ^ 2 / 8) / 2 =
    -fullWeightExponent ε * momentumLength v ^ 2 / 16 by ring] using hb

theorem uniform_frozenIntersection (ε : ℝ≥0) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : Point d,
        (∫ ξ : Point d, frozenIntersectionIndicator ε t v ξ) /
          weyl d 1 ((d : ℝ) / 2) ≤
            C * Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 16) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨fullRadialMassBound ε 0 (fullWeightExponent ε) (fullWeightExponent ε)
    (T + 800 * (ε : ℝ) ^ 2) (fullWeightExponent ε), max D 4, ?_⟩
  intro d hd t ht htT v
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  let e : Point d := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one _
  exact (normalized_frozenIntersection_le hd4 ε ht htT hp e he v).trans_eq (mul_comm _ _)

end HighDimensionalNeumannPolya
