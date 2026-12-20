module

public import HighDimensionalNeumannPolya.FrequencySpace
public import HighDimensionalNeumannPolya.L2Restriction

/-!
Uniform norm control of the actual Fourier trial map. The bound depends
only on dimension and frequency support, and not on the open set.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem frequencyTrial_value_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) :
    value Ω (frequencyTrial Ω hfinite f hf) = fourierRestriction Ω f :=
  Lp.ext ((frequencyTrial_value_L2_coeFn Ω hfinite f hf).trans
    (fourierRestriction_coeFn Ω f).symm)

theorem frequencyTrial_gradient_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (i : Fin d) :
    gradient Ω (frequencyTrial Ω hfinite f hf) i =
      fourierRestriction Ω (coordinateMultiplier hf i) :=
  Lp.ext ((frequencyTrial_gradient_L2_coeFn Ω hfinite f hf i).trans
    (fourierRestriction_coeFn Ω (coordinateMultiplier hf i)).symm)

theorem norm_frequencyTrial_value_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) :
    ‖value Ω (frequencyTrial Ω hfinite f hf)‖ ≤ ‖f‖ := by
  rw [frequencyTrial_value_eq Ω hfinite f hf]
  exact norm_fourierRestriction_apply_le Ω f

theorem norm_frequencyTrial_coordinateGradient_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (i : Fin d) :
    ‖gradient Ω (frequencyTrial Ω hfinite f hf) i‖ ≤ (2 * Real.pi * R) * ‖f‖ := by
  rw [frequencyTrial_gradient_eq Ω hfinite f hf i]
  exact (norm_fourierRestriction_apply_le Ω _).trans (norm_coordinateMultiplier_le hf i)

theorem norm_frequencyTrial_sq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) :
    ‖frequencyTrial Ω hfinite f hf‖ ^ 2 ≤
      (1 + (d : ℝ) * (2 * Real.pi * R) ^ 2) * ‖f‖ ^ 2 := by
  let v := frequencyTrial Ω hfinite f hf
  have hid : ‖v‖ ^ 2 = ‖value Ω v‖ ^ 2 + ∑ i : Fin d, ‖gradient Ω v i‖ ^ 2 := by
    have hp := WithLp.prod_norm_sq_eq_of_L2 v.val
    change ‖v‖ ^ 2 = ‖value Ω v‖ ^ 2 + ‖gradient Ω v‖ ^ 2 at hp
    rw [PiLp.norm_sq_eq_of_L2] at hp
    exact hp
  calc
    ‖v‖ ^ 2 = ‖value Ω v‖ ^ 2 + ∑ i : Fin d, ‖gradient Ω v i‖ ^ 2 := hid
    _ ≤ ‖f‖ ^ 2 + ∑ _i : Fin d, ((2 * Real.pi * R) * ‖f‖) ^ 2 := by
      apply add_le_add
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (norm_frequencyTrial_value_le Ω hfinite f hf)
      · apply Finset.sum_le_sum
        intro i _
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
          (norm_frequencyTrial_coordinateGradient_le Ω hfinite f hf i)
    _ = (1 + (d : ℝ) * (2 * Real.pi * R) ^ 2) * ‖f‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      ring

def frequencyTrialNormBound (d : ℕ) (R : ℝ≥0) : ℝ :=
  Real.sqrt (1 + (d : ℝ) * (2 * Real.pi * R) ^ 2)

theorem norm_frequencyTrial_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) :
    ‖frequencyTrial Ω hfinite f hf‖ ≤ frequencyTrialNormBound d R * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, frequencyTrialNormBound, Real.sq_sqrt (by positivity)]
  exact norm_frequencyTrial_sq_le Ω hfinite f hf

/-- The actual bounded trial map into the complete weak Sobolev graph. -/
def frequencyTrialMap (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    frequencySpace (d := d) R →L[ℂ] Sobolev Ω :=
  (frequencyTrialLinear Ω hfinite R).mkContinuous (frequencyTrialNormBound d R)
    (fun f => by
      change ‖frequencyTrial Ω hfinite f.val (frequencySpace_hasSupport f)‖ ≤
        frequencyTrialNormBound d R * ‖f.val‖
      exact norm_frequencyTrial_le Ω hfinite f.val (frequencySpace_hasSupport f))

theorem frequencyTrialMap_apply (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) :
    frequencyTrialMap Ω hfinite R f =
      frequencyTrial Ω hfinite f.val (frequencySpace_hasSupport f) := rfl

end HighDimensionalNeumannPolya.ComplexNeumann
