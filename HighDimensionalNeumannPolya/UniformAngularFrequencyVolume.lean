module

public import HighDimensionalNeumannPolya.AngularFrequencyVolume
public import HighDimensionalNeumannPolya.UniformPolynomialWeight

/-!
Unconditional uniform choices of exponent, dimension threshold and mass
constant for all coordinate bands and all unit directions.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

theorem fullWeightExponent_angular_regularization_small (ε : ℝ≥0) :
    1600 * (4 * (fullWeightExponent ε + 2 * fullWeightExponent ε +
      2 * fullWeightExponent ε)) * (ε : ℝ) ^ 2 < 1 / 2 := by
  have h : fullWeightExponent ε * (ε : ℝ) ^ 2 < 1 / 128000 := by
    unfold fullWeightExponent
    rw [one_div_mul_eq_div]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [sq_nonneg (ε : ℝ)]
  linarith only [h]

theorem fullWeightExponent_angular_direction_small (ε : ℝ≥0) :
    4 * fullWeightExponent ε < 1 / 2 := by
  linarith only [fullWeightExponent_le ε]

theorem angularNegativeRadialConstant_mono (ε : ℝ≥0) (δ c : ℝ)
    {t T k : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hk : 0 ≤ k) :
    angularNegativeRadialConstant ε δ c t k ≤ angularNegativeRadialConstant ε δ c T k := by
  unfold angularNegativeRadialConstant
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hsq : t ^ 2 ≤ T ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr htT) (by linarith only [ht, htT] : 0 ≤ T + t)
    nlinarith only [hm]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem angularRadialMassConstant_mono (ε : ℝ≥0) (N : ℕ)
    {δ c t T k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (htT : t ≤ T) (hk : 0 ≤ k) :
    angularRadialMassConstant ε N δ c t k ≤ angularRadialMassConstant ε N δ c T k := by
  unfold angularRadialMassConstant
  apply mul_le_mul (polynomialEnvelopeConstant_mono N hδ hc htT)
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (angularNegativeRadialConstant_mono ε δ c ht htT hk) (Real.sqrt_nonneg _))
  · exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg (angularNegativeRadialConstant_nonneg ε δ c t k) (Real.sqrt_nonneg _))
  · exact polynomialEnvelopeConstant_nonneg N hδ c T

def uniformAngularVolumeConstant (ε : ℝ≥0) (N : ℕ) (T : ℝ) : ℝ :=
  Real.sqrt 2 * angularRadialMassConstant ε N (fullWeightExponent ε)
    (fullWeightExponent ε) T (fullWeightExponent ε) +
      4 * polynomialEnvelopeConstant N (fullWeightExponent ε) (fullWeightExponent ε) T *
        sphereJointMomentBound ε (fullWeightExponent ε + 2 * fullWeightExponent ε)
          (fullWeightExponent ε)

theorem uniformAngularVolumeConstant_nonneg (ε : ℝ≥0) (N : ℕ) (T : ℝ) :
    0 ≤ uniformAngularVolumeConstant ε N T :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (angularRadialMassConstant_nonneg ε N (fullWeightExponent_pos ε) _ _ _))
    (mul_nonneg (mul_nonneg (by norm_num)
      (polynomialEnvelopeConstant_nonneg N (fullWeightExponent_pos ε) _ _))
      (sphereJointMomentBound_nonneg ε _ _))

theorem uniform_fullBandFrequencyWeight (ε : ℝ≥0) {T : ℝ} (_hT : 0 ≤ T) (N : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ e : Point d, ‖e‖ = 1 → ∀ s : Finset (Fin d),
        (∫ ξ : Point d, fullBandFrequencyWeight ε N (fullWeightExponent ε) t e s ξ) /
          weyl d 1 ((d : ℝ) / 2) ≤
            uniformAngularVolumeConstant ε N T * Real.exp (-(s.card : ℝ) / 32) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd t ht htT e he s
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  have h := normalized_fullBandFrequencyWeight_exponential hd4 ε N
    (fullWeightExponent_pos ε) (fullWeightExponent_pos ε).le ht
    (fullWeightExponent_pos ε) (fullWeightExponent_decay ε) hp e he s
    (fullWeightExponent_angular_regularization_small ε)
    (fullWeightExponent_angular_direction_small ε)
  apply h.trans (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (angularRadialMassConstant_mono ε N
      (fullWeightExponent_pos ε) (fullWeightExponent_pos ε).le ht htT
      (fullWeightExponent_pos ε).le) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (polynomialEnvelopeConstant_mono N (fullWeightExponent_pos ε)
        (fullWeightExponent_pos ε).le htT) (by norm_num))
      (sphereJointMomentBound_nonneg ε _ _))

end HighDimensionalNeumannPolya
