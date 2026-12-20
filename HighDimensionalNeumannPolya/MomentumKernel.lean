module

public import HighDimensionalNeumannPolya.FourierKernel
public import HighDimensionalNeumannPolya.FrozenSource

/-!
The double physical momentum commutator of the actual restriction Gram
operator has the kernel `(2π)² ‖ξ - η‖² Fourier χ (ξ - η)`.
All coefficient vectors are zero extended outside their frequency ball.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def momentumSymbol (i : Fin d) (ξ : Point d) : ℂ :=
  ((2 * Real.pi * ξ i : ℝ) : ℂ)

theorem continuous_positionKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    Continuous (positionKernel Ω ξ) :=
  (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_positionIndicator Ω hfinite)).comp
      (continuous_const.sub continuous_id)

theorem integrable_positionKernel_mul (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) (ξ : Point d) :
    Integrable (fun η => positionKernel Ω ξ η * f.val η) := by
  apply (frequency_integrable (frequencySpace_hasSupport f)).bdd_mul
    (continuous_positionKernel Ω hfinite ξ).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun η =>
    Real.norm_fourier_le_integral_norm (positionIndicator Ω) (ξ - η)

theorem integrable_positionKernel_momentum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) (ξ : Point d) (i : Fin d) :
    Integrable (fun η => positionKernel Ω ξ η * momentumSymbol i η * f.val η) := by
  refine (integrable_positionKernel_mul Ω hfinite R (momentum R i f) ξ).congr ?_
  filter_upwards [momentum_coeFn R i f] with η hm
  rw [hm]
  exact (mul_assoc _ _ _).symm

theorem integrable_positionKernel_momentum_sq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) (ξ : Point d) (i : Fin d) :
    Integrable (fun η => positionKernel Ω ξ η * momentumSymbol i η ^ 2 * f.val η) := by
  refine (integrable_positionKernel_mul Ω hfinite R
    (momentum R i (momentum R i f)) ξ).congr ?_
  filter_upwards [momentum_coeFn R i (momentum R i f), momentum_coeFn R i f]
    with η hmm hm
  rw [hmm, hm]
  change positionKernel Ω ξ η * (momentumSymbol i η *
    (momentumSymbol i η * f.val η)) = _
  ring

theorem integral_positionKernel_momentum (Ω : Opens (Point d))
    (R : ℝ≥0) (f : frequencySpace (d := d) R) (ξ : Point d) (i : Fin d) :
    (∫ η, positionKernel Ω ξ η * (momentum R i f).val η) =
      ∫ η, positionKernel Ω ξ η * momentumSymbol i η * f.val η := by
  apply integral_congr_ae
  filter_upwards [momentum_coeFn R i f] with η hm
  rw [hm]
  exact (mul_assoc _ _ _).symm

theorem integral_positionKernel_momentum_sq (Ω : Opens (Point d))
    (R : ℝ≥0) (f : frequencySpace (d := d) R) (ξ : Point d) (i : Fin d) :
    (∫ η, positionKernel Ω ξ η * (momentum R i (momentum R i f)).val η) =
      ∫ η, positionKernel Ω ξ η * momentumSymbol i η ^ 2 * f.val η := by
  apply integral_congr_ae
  filter_upwards [momentum_coeFn R i (momentum R i f), momentum_coeFn R i f]
    with η hmm hm
  rw [hmm, hm]
  change positionKernel Ω ξ η * (momentumSymbol i η *
    (momentumSymbol i η * f.val η)) = _
  ring

set_option maxHeartbeats 800000 in
theorem coordinateCommutator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) (i : Fin d) :
    let P := FrozenTrial.gram (coefficientRestriction Ω R)
    let A := momentum R i
    ((A * A * P + P * (A * A) - (2 : ℂ) • (A * P * A)) f).val =ᵐ[volume]
      (Metric.closedBall 0 (R : ℝ)).indicator
        (fun ξ => ∫ η, (momentumSymbol i ξ - momentumSymbol i η) ^ 2 *
          positionKernel Ω ξ η * f.val η) := by
  let P := FrozenTrial.gram (coefficientRestriction Ω R)
  let A := momentum R i
  change ((A (A (P f)) + P (A (A f)) - (2 : ℂ) • A (P (A f)))).val =ᵐ[volume] _
  filter_upwards [
    Lp.coeFn_sub (A (A (P f)) + P (A (A f))).val ((2 : ℂ) • A (P (A f))).val,
    Lp.coeFn_add (A (A (P f))).val (P (A (A f))).val,
    Lp.coeFn_smul (2 : ℂ) (A (P (A f))).val,
    momentum_coeFn R i (A (P f)), momentum_coeFn R i (P f),
    momentum_coeFn R i (P (A f)),
    coefficientGram_kernel Ω hfinite R f,
    coefficientGram_kernel Ω hfinite R (A f),
    coefficientGram_kernel Ω hfinite R (A (A f))]
      with ξ hs ha hc hmm hm hma hp hpa hpaa
  change ((A (A (P f))).val + (P (A (A f))).val -
    (2 : ℂ) • (A (P (A f))).val) ξ = _
  change ((A (A (P f))).val + (P (A (A f))).val -
    (2 : ℂ) • (A (P (A f))).val) ξ = _ at hs
  change (A (A (P f)) + P (A (A f))).val ξ =
    (A (A (P f))).val ξ + (P (A (A f))).val ξ at ha
  change ((2 : ℂ) • A (P (A f))).val ξ = (2 : ℂ) * (A (P (A f))).val ξ at hc
  change (A (A (P f))).val ξ = momentumSymbol i ξ * (A (P f)).val ξ at hmm
  change (A (P f)).val ξ = momentumSymbol i ξ * (P f).val ξ at hm
  change (A (P (A f))).val ξ = momentumSymbol i ξ * (P (A f)).val ξ at hma
  change (P f).val ξ = _ at hp
  change (P (A f)).val ξ = _ at hpa
  change (P (A (A f))).val ξ = _ at hpaa
  rw [hs, Pi.sub_apply, ha, hc, hmm, hm, hma, hp, hpa, hpaa]
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [Set.indicator_of_mem hξ]
    rw [integral_positionKernel_momentum_sq Ω R f ξ i,
      integral_positionKernel_momentum Ω R f ξ i]
    have h0 := integrable_positionKernel_mul Ω hfinite R f ξ
    have h1 := integrable_positionKernel_momentum Ω hfinite R f ξ i
    have h2 := integrable_positionKernel_momentum_sq Ω hfinite R f ξ i
    calc
      _ = (∫ η, momentumSymbol i ξ ^ 2 * (positionKernel Ω ξ η * f.val η)) +
          (∫ η, positionKernel Ω ξ η * momentumSymbol i η ^ 2 * f.val η) -
          (∫ η, (2 * momentumSymbol i ξ) *
            (positionKernel Ω ξ η * momentumSymbol i η * f.val η)) := by
        rw [integral_const_mul, integral_const_mul]
        change momentumSymbol i ξ * (momentumSymbol i ξ * _) + _ -
          (2 : ℂ) * (momentumSymbol i ξ * _) = _
        ring
      _ = ∫ η, momentumSymbol i ξ ^ 2 * (positionKernel Ω ξ η * f.val η) +
          positionKernel Ω ξ η * momentumSymbol i η ^ 2 * f.val η -
          (2 * momentumSymbol i ξ) *
            (positionKernel Ω ξ η * momentumSymbol i η * f.val η) := by
        rw [← integral_add (h0.const_mul (momentumSymbol i ξ ^ 2)) h2]
        exact (integral_sub ((h0.const_mul (momentumSymbol i ξ ^ 2)).add h2)
          (h1.const_mul (2 * momentumSymbol i ξ))).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun η => by ring
  · simp only [Set.indicator_of_notMem hξ, mul_zero, sub_zero, add_zero]

theorem integrable_coordinateCommutatorKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) (ξ : Point d) (i : Fin d) :
    Integrable (fun η => (momentumSymbol i ξ - momentumSymbol i η) ^ 2 *
      positionKernel Ω ξ η * f.val η) := by
  have h0 := integrable_positionKernel_mul Ω hfinite R f ξ
  have h1 := integrable_positionKernel_momentum Ω hfinite R f ξ i
  have h2 := integrable_positionKernel_momentum_sq Ω hfinite R f ξ i
  refine (((h0.const_mul (momentumSymbol i ξ ^ 2)).add h2).sub
    (h1.const_mul (2 * momentumSymbol i ξ))).congr ?_
  exact Filter.Eventually.of_forall fun η => by
    change momentumSymbol i ξ ^ 2 * (positionKernel Ω ξ η * f.val η) +
      positionKernel Ω ξ η * momentumSymbol i η ^ 2 * f.val η -
      (2 * momentumSymbol i ξ) * (positionKernel Ω ξ η * momentumSymbol i η *
        f.val η) = _
    ring

theorem sum_momentumSymbol_sub_sq (ξ η : Point d) :
    (∑ i : Fin d, (momentumSymbol i ξ - momentumSymbol i η) ^ 2) =
      (((2 * Real.pi) ^ 2 * ‖ξ - η‖ ^ 2 : ℝ) : ℂ) := by
  simp only [momentumSymbol, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum]
  congr 1
  have hnorm : ‖ξ - η‖ ^ 2 = ∑ i : Fin d, (ξ i - η i) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hnorm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem doubleCommutator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) :
    (FrozenTrial.doubleCommutator (FrozenTrial.gram (coefficientRestriction Ω R))
      (momentum R) f).val =ᵐ[volume]
      (Metric.closedBall 0 (R : ℝ)).indicator
        (fun ξ => ∫ η, (((2 * Real.pi) ^ 2 * ‖ξ - η‖ ^ 2 : ℝ) : ℂ) *
          positionKernel Ω ξ η * f.val η) := by
  let P := FrozenTrial.gram (coefficientRestriction Ω R)
  let u : Fin d → frequencySpace (d := d) R := fun i =>
    (momentum R i * momentum R i * P + P * (momentum R i * momentum R i) -
      (2 : ℂ) • (momentum R i * P * momentum R i)) f
  have hs : (∑ i : Fin d, u i).val =ᵐ[volume] fun ξ => ∑ i : Fin d, (u i).val ξ := by
    change (coefficientInclusion R (∑ i : Fin d, u i) : Point d → ℂ) =ᵐ[volume] _
    rw [map_sum]
    exact Lp.coeFn_fun_finsetSum Finset.univ (fun i => (u i).val)
  have hu : ∀ᵐ ξ ∂volume, ∀ i : Fin d, (u i).val ξ =
      (Metric.closedBall 0 (R : ℝ)).indicator
        (fun ξ => ∫ η, (momentumSymbol i ξ - momentumSymbol i η) ^ 2 *
          positionKernel Ω ξ η * f.val η) ξ :=
    ae_all_iff.mpr fun i => coordinateCommutator_kernel Ω hfinite R f i
  simp only [FrozenTrial.doubleCommutator, sum_apply]
  change (∑ i : Fin d, u i).val =ᵐ[volume] _
  filter_upwards [hs, hu] with ξ hs hu
  rw [hs]
  simp_rw [hu]
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [Set.indicator_of_mem hξ]
    rw [← integral_finsetSum Finset.univ
      (fun i _ => integrable_coordinateCommutatorKernel Ω hfinite R f ξ i)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => by
      dsimp only
      rw [← Finset.sum_mul, ← Finset.sum_mul, sum_momentumSymbol_sub_sq]
  · simp only [Set.indicator_of_notMem hξ, Finset.sum_const_zero]

theorem weightedDoubleCommutator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k : FrequencyWeight d R) (f : frequencySpace (d := d) R) :
    ((k.operator * FrozenTrial.doubleCommutator
      (FrozenTrial.gram (coefficientRestriction Ω R)) (momentum R) * k.operator)
        f).val =ᵐ[volume]
      (Metric.closedBall 0 (R : ℝ)).indicator
        (fun ξ => (k.symbol ξ : ℂ) * ∫ η,
          (((2 * Real.pi) ^ 2 * ‖ξ - η‖ ^ 2 : ℝ) : ℂ) *
            positionKernel Ω ξ η * (k.symbol η : ℂ) * f.val η) := by
  have hint (ξ : Point d) :
      (∫ η, (((2 * Real.pi) ^ 2 * ‖ξ - η‖ ^ 2 : ℝ) : ℂ) *
          positionKernel Ω ξ η * (k.operator f).val η) =
        ∫ η, (((2 * Real.pi) ^ 2 * ‖ξ - η‖ ^ 2 : ℝ) : ℂ) *
          positionKernel Ω ξ η * (k.symbol η : ℂ) * f.val η := by
    apply integral_congr_ae
    filter_upwards [k.operator_coeFn f] with η hk
    rw [hk]
    ring
  filter_upwards [k.operator_coeFn
    (FrozenTrial.doubleCommutator
      (FrozenTrial.gram (coefficientRestriction Ω R)) (momentum R) (k.operator f)),
    doubleCommutator_kernel Ω hfinite R (k.operator f)] with ξ hk hd
  change (k.operator (FrozenTrial.doubleCommutator
    (FrozenTrial.gram (coefficientRestriction Ω R)) (momentum R) (k.operator f))).val ξ = _
  rw [hk, hd]
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [Set.indicator_of_mem hξ, hint]
  · simp only [Set.indicator_of_notMem hξ, mul_zero]

end HighDimensionalNeumannPolya.ComplexNeumann
