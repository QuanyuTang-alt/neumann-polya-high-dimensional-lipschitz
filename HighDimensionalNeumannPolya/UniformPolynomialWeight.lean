module

public import HighDimensionalNeumannPolya.EuclideanPolynomialWeight

/-!
Unconditional choices of the small exponent and dimension threshold in
mix:rad. The final constant is uniform in the dimension, in the unit
direction, and in t on a fixed nonnegative bounded interval.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

def fullWeightExponent (ε : ℝ≥0) : ℝ :=
  1 / (128000 * (1 + (ε : ℝ) ^ 2))

theorem fullWeightExponent_pos (ε : ℝ≥0) : 0 < fullWeightExponent ε := by
  unfold fullWeightExponent
  positivity

theorem fullWeightExponent_le (ε : ℝ≥0) : fullWeightExponent ε ≤ 1 / 128000 := by
  unfold fullWeightExponent
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith only [sq_nonneg (ε : ℝ)]

theorem fullWeightExponent_decay (ε : ℝ≥0) :
    fullWeightExponent ε + fullWeightExponent ε ≤ 1 / 4 := by
  linarith only [fullWeightExponent_le ε]

theorem fullWeightExponent_direction_small (ε : ℝ≥0) :
    2 * fullWeightExponent ε < 1 / 2 := by
  linarith only [fullWeightExponent_le ε]

theorem fullWeightExponent_regularization_small (ε : ℝ≥0) :
    1600 * (2 * (fullWeightExponent ε + 2 * fullWeightExponent ε +
      2 * fullWeightExponent ε)) * (ε : ℝ) ^ 2 < 1 / 2 := by
  have h : fullWeightExponent ε * (ε : ℝ) ^ 2 < 1 / 128000 := by
    unfold fullWeightExponent
    rw [one_div_mul_eq_div]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [sq_nonneg (ε : ℝ)]
  linarith only [h]

theorem polynomialEnvelopeConstant_mono (N : ℕ) {δ c t T : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hT : t ≤ T) :
    polynomialEnvelopeConstant N δ c t ≤ polynomialEnvelopeConstant N δ c T := by
  unfold polynomialEnvelopeConstant
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have h := mul_le_mul_of_nonneg_left hT hc
    linarith only [h])) (by positivity)

theorem negativeRadialEnvelopeConstant_mono (ε : ℝ≥0) (a b : ℝ)
    {t T k : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hk : 0 ≤ k) :
    negativeRadialEnvelopeConstant ε t a b k ≤
      negativeRadialEnvelopeConstant ε T a b k := by
  unfold negativeRadialEnvelopeConstant
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le)
    (sphereJointMomentBound_nonneg ε (a + 2 * k) b)
  apply Real.exp_le_exp.mpr
  have hsq : t ^ 2 ≤ T ^ 2 := by
    nlinarith only [ht, hT, mul_nonneg (sub_nonneg.mpr hT) (by linarith only [ht, hT] : 0 ≤ T + t)]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem fullRadialMassBound_mono (ε : ℝ≥0) (N : ℕ) {δ c t T k : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c) (ht : 0 ≤ t) (hT : t ≤ T) (hk : 0 ≤ k) :
    fullRadialMassBound ε N δ c t k ≤ fullRadialMassBound ε N δ c T k := by
  unfold fullRadialMassBound
  apply mul_le_mul (polynomialEnvelopeConstant_mono N hδ hc hT)
  · exact add_le_add_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (negativeRadialEnvelopeConstant_mono ε _ _ ht hT hk) (Real.exp_pos _).le)
        (Real.sqrt_nonneg _)) _
  · exact add_nonneg
      (mul_nonneg (by norm_num) (sphereJointMomentBound_nonneg ε _ _))
      (mul_nonneg (mul_nonneg (negativeRadialEnvelopeConstant_nonneg ε t _ _ k)
        (Real.exp_pos _).le) (Real.sqrt_nonneg _))
  · exact polynomialEnvelopeConstant_nonneg N hδ c T

theorem uniform_fullFrequencyWeight (ε : ℝ≥0) {T : ℝ} (_hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ e : Point d, ‖e‖ = 1 →
        (∫ ξ : Point d, fullFrequencyWeight ε N (fullWeightExponent ε) t e ξ) /
          weyl d 1 ((d : ℝ) / 2) ≤ C := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨fullRadialMassBound ε N (fullWeightExponent ε) (fullWeightExponent ε) T
    (fullWeightExponent ε), max D 4, ?_⟩
  intro d hd t ht htT e he
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact (normalized_fullFrequencyWeight_le hd4 ε N
    (fullWeightExponent_pos ε) (fullWeightExponent_pos ε).le ht
    (fullWeightExponent_pos ε) (fullWeightExponent_decay ε) hp e he
    (fullWeightExponent_regularization_small ε)
    (fullWeightExponent_direction_small ε)).trans
      (fullRadialMassBound_mono ε N (fullWeightExponent_pos ε)
        (fullWeightExponent_pos ε).le ht htT (fullWeightExponent_pos ε).le)

end HighDimensionalNeumannPolya
