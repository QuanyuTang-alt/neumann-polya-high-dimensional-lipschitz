module

public import HighDimensionalNeumannPolya.RestrictionTraceExact

/-!
Exact weighted Fourier restriction formulas, obtained from genuine
frequency-plane vectors and the Hilbert-basis characterization.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ} {R : ℝ≥0}

namespace FrequencyWeight

variable (a : FrequencyWeight d R)

def squareMass : ℝ :=
  ∫ ξ in Metric.closedBall (0 : Point d) (R : ℝ), a.symbol ξ ^ 2

theorem norm_operator_apply_le (f : frequencySpace (d := d) R) :
    ‖a.operator f‖ ≤ (a.bound : ℝ) * ‖f‖ :=
  norm_frequencyMultiplier_apply_le _ _ _ _ _ _

theorem norm_operator_le : ‖a.operator‖ ≤ (a.bound : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ a.bound.coe_nonneg
  exact a.norm_operator_apply_le

theorem norm_operator_frequencyPlane_sq (y : Point d) :
    ‖a.operator (frequencyPlane R y)‖ ^ 2 = a.squareMass := by
  change ‖(a.operator (frequencyPlane R y)).val‖ ^ 2 = _
  rw [← integral_L2_norm_sq, squareMass, ← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [a.operator_coeFn (frequencyPlane R y),
    frequencyPlane_coeFn R y] with ξ hm hp
  rw [hm, hp]
  by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [Set.indicator_of_mem h, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_forwardPhase, mul_one, sq_abs]
  · simp [h]

theorem squareMass_nonnegative : 0 ≤ a.squareMass := by
  rw [← a.norm_operator_frequencyPlane_sq (0 : Point d)]
  exact sq_nonneg _

theorem squareMass_le : a.squareMass ≤
    (a.bound : ℝ) ^ 2 * volume.real (Metric.closedBall (0 : Point d) R) := by
  rw [← a.norm_operator_frequencyPlane_sq (0 : Point d),
    ← norm_frequencyPlane_sq R (0 : Point d), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (a.norm_operator_apply_le _) 2

theorem inner_operator_frequencyPlane (y : Point d)
    (f : frequencySpace (d := d) R) :
    ⟪a.operator (frequencyPlane R y), f⟫_ℂ =
      𝓕⁻ ((a.operator f).val : Point d → ℂ) y := by
  calc
    _ = ⟪frequencyPlane R y, a.operator f⟫_ℂ :=
      a.operator_selfAdjoint.isSymmetric _ _
    _ = _ := inner_frequencyPlane R y (a.operator f)

end FrequencyWeight

theorem finite_weighted_restriction_trace_le {ι : Type*}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : FrequencyWeight d R) (e : ι → frequencySpace (d := d) R)
    (he : Orthonormal ℂ e) (s : Finset ι) :
    ∑ i ∈ s, ‖weightedRestriction Ω R a (e i)‖ ^ 2 ≤
      volume.real (Ω : Set (Point d)) * a.squareMass := by
  change ∑ i ∈ s, ‖coefficientRestriction Ω R (a.operator (e i))‖ ^ 2 ≤ _
  simp_rw [norm_restriction_sq]
  rw [← integral_finsetSum s (fun i _ => integrable_restriction_sq Ω R (a.operator (e i)))]
  calc
    _ ≤ ∫ x in (Ω : Set (Point d)), a.squareMass := by
      apply integral_mono_ae
        (integrable_finsetSum s (fun i _ =>
          integrable_restriction_sq Ω R (a.operator (e i))))
        (integrableOn_const hfinite.ne)
      apply Filter.Eventually.of_forall
      intro x
      simp_rw [← a.inner_operator_frequencyPlane]
      have h := he.sum_inner_products_le (s := s) (a.operator (frequencyPlane R x))
      simpa only [norm_inner_symm, a.norm_operator_frequencyPlane_sq] using h
    _ = _ := by simp [mul_comm]

theorem weightedRestriction_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (a : FrequencyWeight d R) :
    hilbertSchmidtSq (weightedRestriction Ω R a) =
      ENNReal.ofReal (volume.real (Ω : Set (Point d)) * a.squareMass) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (frequencySpace (d := d) R)
  let := frequency_hilbertBasis_countable R b
  rw [hilbertSchmidtSq_eq_hilbertBasis_tsum _ b]
  have hi (i : ι) : ENNReal.ofReal (‖weightedRestriction Ω R a (b i)‖ ^ 2) =
      ∫⁻ x in (Ω : Set (Point d)),
        ENNReal.ofReal (‖𝓕⁻ ((a.operator (b i)).val : Point d → ℂ) x‖ ^ 2) := by
    change ENNReal.ofReal (‖coefficientRestriction Ω R (a.operator (b i))‖ ^ 2) = _
    rw [norm_restriction_sq]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_restriction_sq Ω R (a.operator (b i)))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  simp_rw [hi]
  rw [← lintegral_tsum]
  · have hp (x : Point d) :
        ∑' i, ENNReal.ofReal (‖𝓕⁻ ((a.operator (b i)).val : Point d → ℂ) x‖ ^ 2) =
          ENNReal.ofReal a.squareMass := by
      simp_rw [← a.inner_operator_frequencyPlane]
      calc
        _ = ∑' i, ENNReal.ofReal (‖⟪b i, a.operator (frequencyPlane R x)⟫_ℂ‖ ^ 2) := by
          apply tsum_congr
          intro i
          rw [norm_inner_symm]
        _ = _ := by
          rw [hilbertBasis_tsum_ofReal_norm_inner_sq, a.norm_operator_frequencyPlane_sq]
    simp_rw [hp]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_const hfinite.ne)
      (Filter.Eventually.of_forall fun _ => a.squareMass_nonnegative)]
    simp [mul_comm]
  · intro i
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_inverseFourierIntegral (frequency_integrable
        (frequencySpace_hasSupport (a.operator (b i))))).norm.pow 2).aemeasurable

theorem weightedRestriction_hilbertSchmidtSq_lt_top (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (a : FrequencyWeight d R) :
    hilbertSchmidtSq (weightedRestriction Ω R a) < ∞ := by
  rw [weightedRestriction_hilbertSchmidtSq_eq Ω hfinite a]
  exact ENNReal.ofReal_lt_top

end HighDimensionalNeumannPolya.ComplexNeumann
