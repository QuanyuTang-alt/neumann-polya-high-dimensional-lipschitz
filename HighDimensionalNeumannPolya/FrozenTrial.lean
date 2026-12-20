module

public import HighDimensionalNeumannPolya.FrequencyWeight
public import HighDimensionalNeumannPolya.FrozenSquare
public import HighDimensionalNeumannPolya.ComplexNeumannCount

/-!
Frozen numerator and denominator on the genuine band-limited Hilbert
space, with the manuscript's modulated Sobolev trial functions.
The square-completion identity is proved on those actual functions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)
open FrozenTrial (gram numerator denominator)

variable {d : ℕ}

def weightedRestriction (Ω : Opens (Point d)) (R : ℝ≥0) (k : FrequencyWeight d R) :
    frequencySpace (d := d) R →L[ℂ] L2 Ω :=
  (coefficientRestriction Ω R).comp k.operator

def frozenNumerator (Ω : Opens (Point d)) (R : ℝ≥0)
    (k g : FrequencyWeight d R) (p t : ℝ) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  numerator (weightedRestriction Ω R k) (momentum R) g.operator p t

def frozenDenominator (R : ℝ≥0) (g : FrequencyWeight d R) (t : ℝ) (r : Point d) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  denominator (momentum R) g.operator t (fun i => r i)

def frozenTrialLinear (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k : FrequencyWeight d R) (r : Point d) :
    frequencySpace (d := d) R →ₗ[ℂ] Sobolev Ω :=
  (modulatedTrialLinear Ω hfinite R r).comp k.operator.toLinearMap

theorem frozenTrial_mass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k : FrequencyWeight d R) (r : Point d) (f : frequencySpace (d := d) R) :
    (mass (frozenTrialLinear Ω hfinite R k r f)
      (frozenTrialLinear Ω hfinite R k r f)).re =
      ‖weightedRestriction Ω R k f‖ ^ 2 :=
  modulatedTrial_mass Ω hfinite (k.operator f).val
    (frequencySpace_hasSupport (k.operator f)) r

theorem frozenTrial_energy (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k : FrequencyWeight d R) (r : Point d) (f : frequencySpace (d := d) R) :
    (energy (frozenTrialLinear Ω hfinite R k r f)
      (frozenTrialLinear Ω hfinite R k r f)).re =
      ∑ i : Fin d, ‖weightedRestriction Ω R k (momentum R i f) +
        (r i : ℂ) • weightedRestriction Ω R k f‖ ^ 2 := by
  change (energy (modulatedTrialLinear Ω hfinite R r (k.operator f))
    (modulatedTrialLinear Ω hfinite R r (k.operator f))).re = _
  rw [modulatedTrial_energy_momentum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : momentum R i (k.operator f) = k.operator (momentum R i f) := by
    exact (congrArg (fun A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R =>
      A f) (k.operator_commute_momentum i).eq).symm
  rw [hc]
  rfl

theorem frozen_square_completion (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k g : FrequencyWeight d R) (p t : ℝ) (r : Point d)
    (f : frequencySpace (d := d) R) :
    (⟪f, (frozenNumerator Ω R k g p t -
      frozenDenominator R g t r * frozenDenominator R g t r) f⟫_ℂ).re =
      2 * positiveForm p (frozenTrialLinear Ω hfinite R k r f) -
        ‖gram (weightedRestriction Ω R k) f - frozenDenominator R g t r f‖ ^ 2 := by
  rw [positiveForm, frozenTrial_mass, frozenTrial_energy]
  exact FrozenTrial.square_completion (weightedRestriction Ω R k) (momentum R)
    (momentum_selfAdjoint R) g.operator g.operator_selfAdjoint p t (fun i => r i) f

def penalizedFrozen (Ω : Opens (Point d)) (R : ℝ≥0)
    (k g mc : FrequencyWeight d R) (p t l : ℝ) (r : Point d) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  frozenNumerator Ω R k g p t -
    frozenDenominator R g t r * frozenDenominator R g t r - (l : ℂ) • mc.operator

theorem penalizedFrozen_selfAdjoint (Ω : Opens (Point d)) (R : ℝ≥0)
    (k g mc : FrequencyWeight d R) (p t l : ℝ) (r : Point d) :
    IsSelfAdjoint (penalizedFrozen Ω R k g mc p t l r) := by
  have hD : IsSelfAdjoint (frozenDenominator R g t r) :=
    FrozenTrial.denominator_selfAdjoint (momentum R) (momentum_selfAdjoint R)
      g.operator g.operator_selfAdjoint t (fun i => r i)
  have hsq : IsSelfAdjoint (frozenDenominator R g t r * frozenDenominator R g t r) := by
    simpa only [hD.star_eq] using IsSelfAdjoint.star_mul_self (frozenDenominator R g t r)
  have hreal : IsSelfAdjoint (l : ℂ) := by simp [isSelfAdjoint_iff]
  exact ((FrozenTrial.numerator_selfAdjoint (weightedRestriction Ω R k)
    (momentum R) g.operator g.operator_selfAdjoint p t).sub hsq).sub
      (hreal.smul mc.operator_selfAdjoint)

set_option maxHeartbeats 800000 in
theorem penalized_frozen_square_completion (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k g mc : FrequencyWeight d R) (p t l : ℝ) (r : Point d)
    (f : frequencySpace (d := d) R) :
    (⟪f, penalizedFrozen Ω R k g mc p t l r f⟫_ℂ).re =
      2 * positiveForm p (frozenTrialLinear Ω hfinite R k r f) -
        ‖gram (weightedRestriction Ω R k) f - frozenDenominator R g t r f‖ ^ 2 -
        l * (⟪f, mc.operator f⟫_ℂ).re := by
  have hpen : (⟪f, (l : ℂ) • (mc.operator f)⟫_ℂ).re =
      l * (⟪f, mc.operator f⟫_ℂ).re := by
    change (⟪f.val, (l : ℂ) • (mc.operator f).val⟫_ℂ).re =
      l * (⟪f.val, (mc.operator f).val⟫_ℂ).re
    rw [inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (⟪f, (frozenNumerator Ω R k g p t -
    frozenDenominator R g t r * frozenDenominator R g t r) f -
    (l : ℂ) • (mc.operator f)⟫_ℂ).re = _
  rw [inner_sub_right, Complex.sub_re, frozen_square_completion Ω hfinite, hpen]

end HighDimensionalNeumannPolya.ComplexNeumann
