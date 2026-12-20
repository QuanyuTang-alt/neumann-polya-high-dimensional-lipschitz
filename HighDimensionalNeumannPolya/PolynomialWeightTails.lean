module

public import HighDimensionalNeumannPolya.UniformPolynomialWeight

/-!
Exponential high-endpoint and square-exponential regularization tails
for the actual source weight. These are scalar mass estimates; the
commutator and relative trace tail estimates remain separate obligations.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem momentumToFrequency_physicalMomentum (ξ : Point d) :
    momentumToFrequency (physicalMomentum ξ) = ξ := by
  rw [physicalMomentum, momentumToFrequency, smul_smul,
    inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]

theorem fullFrequencyWeight_eq (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e ξ : Point d) :
    fullFrequencyWeight ε N c t e ξ =
      fullSupportedWeight N c (shellX d 0 ξ) t
        (regularization ε ξ) ⟪physicalMomentum ξ, e⟫_ℝ := by
  rw [fullFrequencyWeight, fullEuclideanWeight, momentumToFrequency_physicalMomentum,
    shellX, add_zero]

theorem measurable_fullFrequencyWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) : Measurable (fullFrequencyWeight ε N c t e) :=
  (measurable_fullEuclideanWeight ε N c t e).comp
    (show Measurable (physicalMomentum (d := d)) from
      (by unfold physicalMomentum; fun_prop))

theorem integrable_fullFrequencyWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) : Integrable (fullFrequencyWeight ε N c t e) :=
  (integrable_fullEuclideanWeight ε N c t hp e).comp_smul
    (by positivity : (2 * Real.pi : ℝ) ≠ 0)

theorem fullFrequencyWeight_nonneg (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e ξ : Point d) : 0 ≤ fullFrequencyWeight ε N c t e ξ := by
  rw [fullFrequencyWeight_eq]
  exact fullSupportedWeight_nonneg N c _ t _ (regularization_nonneg ε ξ)

theorem fullSupportedWeight_gap_le (N : ℕ) {η s t g z R : ℝ}
    (hη : 0 ≤ η) (hg : 0 ≤ g)
    (hgap : 0 ≤ s + t + g → R ≤ s + t + g + g ^ 2) :
    fullSupportedWeight N (η / 2) s t g z ≤
      Real.exp (-η * R / 2) * fullSupportedWeight N η s t g z := by
  unfold fullSupportedWeight
  split_ifs with hx
  · have hm := mul_le_mul_of_nonneg_left (hgap hx) hη
    have he : Real.exp ((η / 2) * (s + t + g + g ^ 2)) ≤
        Real.exp (-η * R / 2) * Real.exp (η * (s + t + g + g ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hm]
    exact (mul_le_mul_of_nonneg_left he
      (pow_nonneg (by positivity : 0 ≤ 1 + |s| + g + |z|) N)).trans_eq (by ring)
  · rw [mul_zero]

def fullFrequencyHighX (ε : ℝ≥0) (N : ℕ) (c t R : ℝ)
    (e : Point d) : Point d → ℝ :=
  {ξ | R ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ}.indicator
    (fullFrequencyWeight ε N c t e)

def fullFrequencyHighG (ε : ℝ≥0) (N : ℕ) (c t G : ℝ)
    (e : Point d) : Point d → ℝ :=
  {ξ | G ≤ regularization ε ξ}.indicator (fullFrequencyWeight ε N c t e)

theorem fullFrequencyHighX_le (ε : ℝ≥0) (N : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (t R : ℝ) (e ξ : Point d) :
    fullFrequencyHighX ε N (η / 2) t R e ξ ≤
      Real.exp (-η * R / 2) * fullFrequencyWeight ε N η t e ξ := by
  unfold fullFrequencyHighX
  by_cases hx : R ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · rw [indicator_of_mem hx, fullFrequencyWeight_eq, fullFrequencyWeight_eq]
    apply fullSupportedWeight_gap_le N hη (regularization_nonneg ε ξ)
    intro _
    unfold shellX
    rw [add_zero]
    unfold frozenXSymbol at hx
    nlinarith only [hx, sq_nonneg (regularization ε ξ)]
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (Real.exp_pos _).le (fullFrequencyWeight_nonneg ε N η t e ξ)

theorem fullFrequencyHighG_le (ε : ℝ≥0) (N : ℕ) {η G : ℝ}
    (hη : 0 ≤ η) (hG : 0 ≤ G) (t : ℝ) (e ξ : Point d) :
    fullFrequencyHighG ε N (η / 2) t G e ξ ≤
      Real.exp (-η * G ^ 2 / 2) * fullFrequencyWeight ε N η t e ξ := by
  unfold fullFrequencyHighG
  by_cases hx : G ≤ regularization ε ξ
  · rw [indicator_of_mem hx, fullFrequencyWeight_eq, fullFrequencyWeight_eq]
    apply fullSupportedWeight_gap_le N hη (regularization_nonneg ε ξ)
    intro hX
    have hsq : G ^ 2 ≤ regularization ε ξ ^ 2 := by
      nlinarith only [hG, hx, mul_nonneg (sub_nonneg.mpr hx)
        (by linarith only [hG, hx] : 0 ≤ regularization ε ξ + G)]
    linarith only [hX, hsq]
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (Real.exp_pos _).le (fullFrequencyWeight_nonneg ε N η t e ξ)

theorem integrable_fullFrequencyHighX (ε : ℝ≥0) (N : ℕ) (c t R : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) : Integrable (fullFrequencyHighX ε N c t R e) :=
  (integrable_fullFrequencyWeight ε N c t hp e).indicator
    (measurableSet_le measurable_const (frozenXSymbol_continuous ε _ t).measurable)

theorem integrable_fullFrequencyHighG (ε : ℝ≥0) (N : ℕ) (c t G : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) : Integrable (fullFrequencyHighG ε N c t G e) :=
  (integrable_fullFrequencyWeight ε N c t hp e).indicator
    (measurableSet_le measurable_const (regularization_continuous ε).measurable)

theorem normalized_fullFrequencyHighX_le (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (R : ℝ) :
    (∫ ξ : Point d, fullFrequencyHighX ε N (fullWeightExponent ε / 2) t R e ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        Real.exp (-fullWeightExponent ε * R / 2) *
          fullRadialMassBound ε N (fullWeightExponent ε) (fullWeightExponent ε) T
            (fullWeightExponent ε) := by
  have h := integral_mono
    (integrable_fullFrequencyHighX ε N _ t R hp e)
    ((integrable_fullFrequencyWeight ε N (fullWeightExponent ε) t hp e).const_mul _)
    (fullFrequencyHighX_le ε N (fullWeightExponent_pos ε).le t R e)
  rw [integral_const_mul] at h
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hb := (normalized_fullFrequencyWeight_le hd ε N (fullWeightExponent_pos ε)
    (fullWeightExponent_pos ε).le ht (fullWeightExponent_pos ε)
    (fullWeightExponent_decay ε) hp e he (fullWeightExponent_regularization_small ε)
    (fullWeightExponent_direction_small ε)).trans
      (fullRadialMassBound_mono ε N (fullWeightExponent_pos ε)
        (fullWeightExponent_pos ε).le ht hT (fullWeightExponent_pos ε).le)
  exact ((div_le_div_of_nonneg_right h hw.le).trans_eq (by
    rw [mul_div_assoc])).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

theorem normalized_fullFrequencyHighG_le (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) {G : ℝ} (hG : 0 ≤ G) :
    (∫ ξ : Point d, fullFrequencyHighG ε N (fullWeightExponent ε / 2) t G e ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        Real.exp (-fullWeightExponent ε * G ^ 2 / 2) *
          fullRadialMassBound ε N (fullWeightExponent ε) (fullWeightExponent ε) T
            (fullWeightExponent ε) := by
  have h := integral_mono
    (integrable_fullFrequencyHighG ε N _ t G hp e)
    ((integrable_fullFrequencyWeight ε N (fullWeightExponent ε) t hp e).const_mul _)
    (fullFrequencyHighG_le ε N (fullWeightExponent_pos ε).le hG t e)
  rw [integral_const_mul] at h
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hb := (normalized_fullFrequencyWeight_le hd ε N (fullWeightExponent_pos ε)
    (fullWeightExponent_pos ε).le ht (fullWeightExponent_pos ε)
    (fullWeightExponent_decay ε) hp e he (fullWeightExponent_regularization_small ε)
    (fullWeightExponent_direction_small ε)).trans
      (fullRadialMassBound_mono ε N (fullWeightExponent_pos ε)
        (fullWeightExponent_pos ε).le ht hT (fullWeightExponent_pos ε).le)
  exact ((div_le_div_of_nonneg_right h hw.le).trans_eq (by
    rw [mul_div_assoc])).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

end HighDimensionalNeumannPolya
