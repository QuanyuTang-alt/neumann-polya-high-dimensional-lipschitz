module

public import HighDimensionalNeumannPolya.SupportedIntersection
public import HighDimensionalNeumannPolya.EdgeInnerIntegral

/-!
Arbitrary polynomial endpoint moments on the genuine regularized
intersection. A scaled quadratic inequality combines the intersection
mass with higher endpoint moments and retains Gaussian displacement decay.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fullSupportedWeight_mono_exponent (N : ℕ) {c C : ℝ} (hC : c ≤ C)
    (s t z : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    fullSupportedWeight N c s t g z ≤ fullSupportedWeight N C s t g z := by
  unfold fullSupportedWeight
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (add_nonneg hx (sq_nonneg g))))
      (pow_nonneg (by positivity) N)
  · exact le_refl 0

theorem fullFrequencyWeight_mono_exponent (ε : ℝ≥0) (N : ℕ) {c C : ℝ}
    (hC : c ≤ C) (t : ℝ) (e ξ : Point d) :
    fullFrequencyWeight ε N c t e ξ ≤ fullFrequencyWeight ε N C t e ξ := by
  rw [fullFrequencyWeight_eq, fullFrequencyWeight_eq]
  exact fullSupportedWeight_mono_exponent N hC _ t _ (regularization_nonneg ε ξ)

theorem fullFrequencyWeight_sq_zero (ε : ℝ≥0) (N : ℕ) (t : ℝ) (e ξ : Point d) :
    fullFrequencyWeight ε N 0 t e ξ ^ 2 =
      fullFrequencyWeight ε (2 * N) 0 t e ξ := by
  rw [fullFrequencyWeight_eq, fullFrequencyWeight_eq]
  unfold fullSupportedWeight
  split_ifs <;> simp only [zero_mul, Real.exp_zero, mul_one, ← pow_mul,
    Nat.mul_comm N 2, zero_pow (by decide : 2 ≠ 0)]

def frozenEndpointMoment (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e v : Point d) : Point d → ℝ :=
  (frozenSupportIntersection ε t v).indicator (fullFrequencyWeight ε N 0 t e)

theorem measurable_frozenEndpointMoment (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e v : Point d) : Measurable (frozenEndpointMoment ε N t e v) :=
  (measurable_fullFrequencyWeight ε N 0 t e).indicator
    (measurableSet_frozenSupportIntersection ε t v)

theorem frozenEndpointMoment_nonneg (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (e v ξ : Point d) : 0 ≤ frozenEndpointMoment ε N t e v ξ :=
  indicator_nonneg (fun y _ => fullFrequencyWeight_nonneg ε N 0 t e y) _

theorem integrable_frozenEndpointMoment (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e v : Point d) : Integrable (frozenEndpointMoment ε N t e v) :=
  (integrable_fullFrequencyWeight ε N 0 t hp e).indicator
    (measurableSet_frozenSupportIntersection ε t v)

theorem quadratic_scaled_bound {l : ℝ} (hl : 0 < l) (a : ℝ) :
    a ≤ l * a ^ 2 + 1 / (4 * l) := by
  have h := div_nonneg (sq_nonneg (2 * l * a - 1))
    (show 0 ≤ 4 * l by positivity)
  have he : (2 * l * a - 1) ^ 2 / (4 * l) =
      l * a ^ 2 - a + 1 / (4 * l) := by
    field_simp
    ring
  rw [he] at h
  linarith only [h]

theorem frozenEndpointMoment_le_scaled (ε : ℝ≥0) (N : ℕ) {c l : ℝ}
    (hc : 0 ≤ c) (hl : 0 < l) (t : ℝ) (e v ξ : Point d) :
    frozenEndpointMoment ε N t e v ξ ≤
      l * fullFrequencyWeight ε (2 * N) c t e ξ +
        (1 / (4 * l)) * frozenIntersectionIndicator ε t v ξ := by
  by_cases hξ : ξ ∈ frozenSupportIntersection ε t v
  · rw [frozenEndpointMoment, indicator_of_mem hξ,
      frozenIntersectionIndicator, indicator_of_mem hξ, mul_one]
    have h := quadratic_scaled_bound hl (fullFrequencyWeight ε N 0 t e ξ)
    rw [fullFrequencyWeight_sq_zero] at h
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (fullFrequencyWeight_mono_exponent ε (2 * N) hc t e ξ)
        hl.le) le_rfl)
  · rw [frozenEndpointMoment, indicator_of_notMem hξ,
      frozenIntersectionIndicator, indicator_of_notMem hξ, mul_zero, add_zero]
    exact mul_nonneg hl.le (fullFrequencyWeight_nonneg ε (2 * N) c t e ξ)

theorem quarter_inverse_exp_mul_double_exp (a : ℝ) :
    (1 / (4 * Real.exp (-a))) * Real.exp (-2 * a) = Real.exp (-a) / 4 := by
  rw [show -2 * a = -a + -a by ring, Real.exp_add]
  field_simp

theorem normalized_frozenEndpointMoment_le (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (v : Point d) :
    (∫ ξ : Point d, frozenEndpointMoment ε N t e v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        (fullRadialMassBound ε (2 * N) (fullWeightExponent ε) (fullWeightExponent ε)
            T (fullWeightExponent ε) +
          fullRadialMassBound ε 0 (fullWeightExponent ε) (fullWeightExponent ε)
            (T + 800 * (ε : ℝ) ^ 2) (fullWeightExponent ε) / 4) *
          Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 32) := by
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  let l : ℝ := Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 32)
  have hl : 0 < l := Real.exp_pos _
  have hm := integral_mono (integrable_frozenEndpointMoment ε N t hp₀ e v)
    (((integrable_fullFrequencyWeight ε (2 * N) (fullWeightExponent ε) t hp₀ e).const_mul l).add
      ((integrable_frozenIntersectionIndicator ε t hp v).const_mul (1 / (4 * l))))
    (frozenEndpointMoment_le_scaled ε N (fullWeightExponent_pos ε).le hl t e v)
  simp only [Pi.add_apply] at hm
  rw [integral_add
    ((integrable_fullFrequencyWeight ε (2 * N) (fullWeightExponent ε) t hp₀ e).const_mul l)
    ((integrable_frozenIntersectionIndicator ε t hp v).const_mul (1 / (4 * l))),
    integral_const_mul, integral_const_mul] at hm
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hdiv := div_le_div_of_nonneg_right hm hw.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  have hM := (normalized_fullFrequencyWeight_le hd ε (2 * N)
    (fullWeightExponent_pos ε) (fullWeightExponent_pos ε).le ht
    (fullWeightExponent_pos ε) (fullWeightExponent_decay ε) hp₀ e he
    (fullWeightExponent_regularization_small ε)
    (fullWeightExponent_direction_small ε)).trans
      (fullRadialMassBound_mono ε (2 * N) (fullWeightExponent_pos ε)
        (fullWeightExponent_pos ε).le ht hT (fullWeightExponent_pos ε).le)
  have hI := normalized_frozenIntersection_le hd ε ht hT hp e he v
  refine (hdiv.trans (add_le_add (mul_le_mul_of_nonneg_left hM hl.le)
    (mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 1 / (4 * l))))).trans_eq ?_
  dsimp only [l]
  rw [← mul_assoc, show -fullWeightExponent ε * momentumLength v ^ 2 / 16 =
    -2 * (fullWeightExponent ε * momentumLength v ^ 2 / 32) by ring,
    show -fullWeightExponent ε * momentumLength v ^ 2 / 32 =
      -(fullWeightExponent ε * momentumLength v ^ 2 / 32) by ring,
    quarter_inverse_exp_mul_double_exp]
  ring

theorem frozenIntersectionIndicator_reverse (ε : ℝ≥0) (t : ℝ) (v ξ : Point d) :
    frozenIntersectionIndicator ε t (-v) (ξ + v) =
      frozenIntersectionIndicator ε t v ξ := by
  have hset : ξ + v ∈ frozenSupportIntersection ε t (-v) ↔
      ξ ∈ frozenSupportIntersection ε t v := by
    change (0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v) ∧
      0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + v + -v)) ↔ _
    rw [add_neg_cancel_right]
    exact and_comm
  by_cases hξ : ξ ∈ frozenSupportIntersection ε t v
  · rw [frozenIntersectionIndicator, indicator_of_mem (hset.mpr hξ),
      frozenIntersectionIndicator, indicator_of_mem hξ]
  · rw [frozenIntersectionIndicator, indicator_of_notMem (hset.not.mpr hξ),
      frozenIntersectionIndicator, indicator_of_notMem hξ]

theorem uniform_frozenEndpointMoment (ε : ℝ≥0) {T : ℝ} (_hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 → ∀ v : Point d,
        (∫ ξ : Point d, frozenEndpointMoment ε N t e v ξ) /
          weyl d 1 ((d : ℝ) / 2) ≤
            C * Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 32) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨fullRadialMassBound ε (2 * N) (fullWeightExponent ε) (fullWeightExponent ε)
    T (fullWeightExponent ε) + fullRadialMassBound ε 0 (fullWeightExponent ε)
      (fullWeightExponent ε) (T + 800 * (ε : ℝ) ^ 2) (fullWeightExponent ε) / 4,
    max D 4, ?_⟩
  intro d hd t ht htT e he v
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact normalized_frozenEndpointMoment_le hd4 ε N ht htT hp e he v

end HighDimensionalNeumannPolya
