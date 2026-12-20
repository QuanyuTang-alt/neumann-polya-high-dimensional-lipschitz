module

public import HighDimensionalNeumannPolya.SupportedPolynomialOverlap

/-!
Polynomial overlap with an actual mark on the left endpoint. A scaled
quadratic estimate retains simultaneous endpoint and displacement decay.
The high shell and regularization marks are derived from the actual weights.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def markedPolynomialOverlap (s : Set (Point d)) (ε : ℝ≥0) (N : ℕ)
    (t : ℝ) (e v : Point d) : Point d → ℝ :=
  s.indicator (frozenPolynomialOverlap ε N t e v)

theorem markedPolynomialOverlap_nonneg (s : Set (Point d)) (ε : ℝ≥0)
    (N : ℕ) (t : ℝ) (e v ξ : Point d) :
    0 ≤ markedPolynomialOverlap s ε N t e v ξ :=
  indicator_nonneg (fun y _ => frozenPolynomialOverlap_nonneg ε N t e v y) _

theorem markedPolynomialOverlap_le (s : Set (Point d)) (ε : ℝ≥0)
    (N : ℕ) (t : ℝ) (e v ξ : Point d) :
    markedPolynomialOverlap s ε N t e v ξ ≤ frozenPolynomialOverlap ε N t e v ξ := by
  by_cases hξ : ξ ∈ s
  · rw [markedPolynomialOverlap, indicator_of_mem hξ]
  · rw [markedPolynomialOverlap, indicator_of_notMem hξ]
    exact frozenPolynomialOverlap_nonneg ε N t e v ξ

theorem integrable_markedPolynomialOverlap {s : Set (Point d)}
    (hs : MeasurableSet s) (ε : ℝ≥0) (N : ℕ) (t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e v : Point d) : Integrable (markedPolynomialOverlap s ε N t e v) :=
  (integrable_frozenPolynomialOverlap ε N t hp e v).indicator hs

theorem markedPolynomialOverlap_le_scaled (s : Set (Point d)) (ε : ℝ≥0)
    (N : ℕ) {c l : ℝ} (hc : 0 ≤ c) (hl : 0 < l) (t : ℝ)
    (e v ξ : Point d) :
    markedPolynomialOverlap s ε N t e v ξ ≤
      l * frozenPolynomialOverlap ε (2 * N) t e v ξ +
        (1 / (4 * l)) * s.indicator (fullFrequencyWeight ε 0 c t e) ξ := by
  by_cases hξ : ξ ∈ s
  · rw [markedPolynomialOverlap, indicator_of_mem hξ, indicator_of_mem hξ]
    by_cases hI : ξ ∈ frozenSupportIntersection ε t v
    · rw [frozenPolynomialOverlap, indicator_of_mem hI,
        frozenPolynomialOverlap, indicator_of_mem hI]
      have hW : 1 ≤ fullFrequencyWeight ε 0 c t e ξ := by
        have h := fullFrequencyWeight_mono_exponent ε 0 hc t e ξ
        rw [fullFrequencyWeight_zero_on_support ε 0 t e ξ hI.1, pow_zero] at h
        exact h
      have h := quadratic_scaled_bound hl
        ((endpointPolynomialBase ε e ξ + endpointPolynomialBase ε e (ξ + v)) ^ N)
      rw [← pow_mul, Nat.mul_comm N 2] at h
      exact h.trans (add_le_add le_rfl (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hW
          (by positivity : (0 : ℝ) ≤ 1 / (4 * l))))
    · rw [frozenPolynomialOverlap, indicator_of_notMem hI]
      exact add_nonneg (mul_nonneg hl.le (frozenPolynomialOverlap_nonneg ε _ t e v ξ))
        (mul_nonneg (by positivity) (fullFrequencyWeight_nonneg ε 0 c t e ξ))
  · rw [markedPolynomialOverlap, indicator_of_notMem hξ, indicator_of_notMem hξ,
      mul_zero, add_zero]
    exact mul_nonneg hl.le (frozenPolynomialOverlap_nonneg ε _ t e v ξ)

theorem balanced_marked_exponentials (a H q A M : ℝ) :
    Real.exp (-a * H / 4 + a * q / 64) * (A * Real.exp (-a * q / 32)) +
      (1 / (4 * Real.exp (-a * H / 4 + a * q / 64))) *
        (Real.exp (-a * H / 2) * M) =
      (A + M / 4) * Real.exp (-a * H / 4 - a * q / 64) := by
  have h₁ : Real.exp (-a * H / 4 + a * q / 64) * Real.exp (-a * q / 32) =
      Real.exp (-a * H / 4 - a * q / 64) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp (-a * H / 2) =
      Real.exp (-a * H / 4 + a * q / 64) *
        Real.exp (-a * H / 4 - a * q / 64) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show Real.exp (-a * H / 4 + a * q / 64) *
      (A * Real.exp (-a * q / 32)) =
      A * (Real.exp (-a * H / 4 + a * q / 64) * Real.exp (-a * q / 32)) by ring,
    h₁, h₂]
  field_simp

def markedOverlapMassBound (ε : ℝ≥0) (N : ℕ) (T : ℝ) : ℝ :=
  frozenOverlapMassBound ε (2 * N) T +
    fullRadialMassBound ε 0 (fullWeightExponent ε) (fullWeightExponent ε) T
      (fullWeightExponent ε) / 4

theorem markedOverlapMassBound_nonneg (ε : ℝ≥0) (N : ℕ) (T : ℝ) :
    0 ≤ markedOverlapMassBound ε N T :=
  add_nonneg (frozenOverlapMassBound_nonneg ε _ T)
    (div_nonneg (fullRadialMassBound_nonneg ε 0 (fullWeightExponent_pos ε) _ _ _)
      (by norm_num))

theorem normalized_markedPolynomialOverlap_le (hd : 4 ≤ d)
    {s : Set (Point d)} (hs : MeasurableSet s) (ε : ℝ≥0) (N : ℕ)
    {t T H M : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (v : Point d)
    (hmass : (∫ ξ : Point d,
      s.indicator (fullFrequencyWeight ε 0 (fullWeightExponent ε / 2) t e) ξ) /
        weyl d 1 ((d : ℝ) / 2) ≤ Real.exp (-fullWeightExponent ε * H / 2) * M) :
    (∫ ξ : Point d, markedPolynomialOverlap s ε N t e v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        (frozenOverlapMassBound ε (2 * N) T + M / 4) *
          Real.exp (-fullWeightExponent ε * H / 4 -
            fullWeightExponent ε * momentumLength v ^ 2 / 64) := by
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  let l := Real.exp (-fullWeightExponent ε * H / 4 +
    fullWeightExponent ε * momentumLength v ^ 2 / 64)
  have hl : 0 < l := Real.exp_pos _
  have hi := (integrable_fullFrequencyWeight ε 0 (fullWeightExponent ε / 2) t hp₀ e).indicator hs
  have hm := integral_mono (integrable_markedPolynomialOverlap hs ε N t hp₀ e v)
    (((integrable_frozenPolynomialOverlap ε (2 * N) t hp₀ e v).const_mul l).add
      (hi.const_mul (1 / (4 * l))))
    (markedPolynomialOverlap_le_scaled s ε N
      (div_nonneg (fullWeightExponent_pos ε).le (by norm_num)) hl t e v)
  simp only [Pi.add_apply] at hm
  rw [integral_add
    ((integrable_frozenPolynomialOverlap ε (2 * N) t hp₀ e v).const_mul l)
    (hi.const_mul (1 / (4 * l))), integral_const_mul, integral_const_mul] at hm
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hdiv := div_le_div_of_nonneg_right hm hw.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  exact (hdiv.trans (add_le_add
    (mul_le_mul_of_nonneg_left (normalized_frozenPolynomialOverlap_le hd ε (2 * N)
      ht hT hp e he v) hl.le)
    (mul_le_mul_of_nonneg_left hmass (by positivity)))).trans_eq
      (balanced_marked_exponentials _ _ _ _ _)

def frozenHighXOverlap (ε : ℝ≥0) (N : ℕ) (t H : ℝ)
    (e v : Point d) : Point d → ℝ :=
  markedPolynomialOverlap {ξ | H ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ} ε N t e v

def frozenHighGOverlap (ε : ℝ≥0) (N : ℕ) (t H : ℝ)
    (e v : Point d) : Point d → ℝ :=
  markedPolynomialOverlap {ξ | H ≤ regularization ε ξ} ε N t e v

theorem normalized_frozenHighXOverlap_le (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (v : Point d) (H : ℝ) :
    (∫ ξ : Point d, frozenHighXOverlap ε N t H e v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ markedOverlapMassBound ε N T *
        Real.exp (-fullWeightExponent ε * H / 4 -
          fullWeightExponent ε * momentumLength v ^ 2 / 64) := by
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  exact normalized_markedPolynomialOverlap_le hd
    (measurableSet_le measurable_const (frozenXSymbol_continuous ε _ t).measurable)
    ε N ht hT hp e he v (normalized_fullFrequencyHighX_le hd ε 0 ht hT hp₀ e he H)

theorem normalized_frozenHighGOverlap_le (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {t T H : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hH : 0 ≤ H)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (v : Point d) :
    (∫ ξ : Point d, frozenHighGOverlap ε N t H e v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ markedOverlapMassBound ε N T *
        Real.exp (-fullWeightExponent ε * H ^ 2 / 4 -
          fullWeightExponent ε * momentumLength v ^ 2 / 64) := by
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  exact normalized_markedPolynomialOverlap_le hd
    (measurableSet_le measurable_const (regularization_continuous ε).measurable)
    ε N ht hT hp e he v (normalized_fullFrequencyHighG_le hd ε 0 ht hT hp₀ e he hH)

end HighDimensionalNeumannPolya
