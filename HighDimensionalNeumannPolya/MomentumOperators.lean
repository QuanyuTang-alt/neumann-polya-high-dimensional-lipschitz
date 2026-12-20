module

public import HighDimensionalNeumannPolya.FrequencyMultiplier
public import HighDimensionalNeumannPolya.ModulatedTrial

/-!
The bounded physical coordinate momenta on the actual coefficient Hilbert
space. Their symbols are `2π ξ_j`, not `ξ_j`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def momentumRadius (R : ℝ≥0) : ℝ≥0 := ⟨2 * Real.pi * R, by positivity⟩

theorem momentumSymbol_bound (R : ℝ≥0) (i : Fin d) (ξ : Point d) (hξ : ‖ξ‖ ≤ R) :
    ‖((2 * Real.pi * ξ i : ℝ) : ℂ)‖ ≤ momentumRadius R := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hi : |ξ i| ≤ ‖ξ‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    (mul_le_mul_of_nonneg_left hξ (by positivity))

def momentum (R : ℝ≥0) (i : Fin d) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  frequencyMultiplier R (fun ξ => ((2 * Real.pi * ξ i : ℝ) : ℂ))
    (by fun_prop) (momentumRadius R) (momentumSymbol_bound R i)

theorem momentum_coeFn (R : ℝ≥0) (i : Fin d) (f : frequencySpace (d := d) R) :
    (momentum R i f).val =ᵐ[volume] fun ξ => ((2 * Real.pi * ξ i : ℝ) : ℂ) * f.val ξ :=
  frequencyMultiplier_coeFn R _ _ _ _ f

theorem momentum_selfAdjoint (R : ℝ≥0) (i : Fin d) :
    IsSelfAdjoint (momentum (d := d) R i) :=
  frequencyMultiplier_selfAdjoint R _ _ _ _ (fun _ => Complex.conj_ofReal _)

theorem coordinateMultiplier_eq_momentum {R : ℝ≥0}
    (f : frequencySpace (d := d) R) (i : Fin d) :
    coordinateMultiplier (frequencySpace_hasSupport f) i =
      Complex.I • (momentum R i f).val := by
  apply Lp.ext
  filter_upwards [coordinateMultiplier_coeFn (frequencySpace_hasSupport f) i,
    momentum_coeFn R i f, Lp.coeFn_smul Complex.I (momentum R i f).val]
    with ξ hc hm hs
  rw [hc, hs, Pi.smul_apply, hm, smul_eq_mul, coordinateAmplitude]
  push_cast
  ring

theorem frequencyMultiplier_commute (R : ℝ≥0)
    (a b : Point d → ℂ) (ha : Measurable a) (hb : Measurable b)
    (A B : ℝ≥0)
    (hA : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖a ξ‖ ≤ A)
    (hB : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖b ξ‖ ≤ B) :
    Commute (frequencyMultiplier R a ha A hA) (frequencyMultiplier R b hb B hB) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [frequencyMultiplier_coeFn R a ha A hA (frequencyMultiplier R b hb B hB f),
    frequencyMultiplier_coeFn R b hb B hB (frequencyMultiplier R a ha A hA f),
    frequencyMultiplier_coeFn R a ha A hA f, frequencyMultiplier_coeFn R b hb B hB f]
    with ξ hab hba hfa hfb
  change (frequencyMultiplier R a ha A hA (frequencyMultiplier R b hb B hB f)).val ξ =
    (frequencyMultiplier R b hb B hB (frequencyMultiplier R a ha A hA f)).val ξ
  rw [hab, hba, hfa, hfb]
  ring

def coefficientRestriction (Ω : Opens (Point d)) (R : ℝ≥0) :
    frequencySpace (d := d) R →L[ℂ] L2 Ω :=
  (fourierRestriction Ω).domRestrict (frequencySpace R)

theorem modulatedTrial_energy_momentum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) (r : Point d) :
    (energy (modulatedTrialLinear Ω hfinite R r f)
      (modulatedTrialLinear Ω hfinite R r f)).re =
      ∑ i : Fin d, ‖coefficientRestriction Ω R (momentum R i f) +
        (r i : ℂ) • coefficientRestriction Ω R f‖ ^ 2 := by
  change (energy (modulatedTrial Ω hfinite f.val (frequencySpace_hasSupport f) r)
    (modulatedTrial Ω hfinite f.val (frequencySpace_hasSupport f) r)).re = _
  rw [modulatedTrial_energy]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateMultiplier_eq_momentum f i, map_smul]
  change ‖Complex.I • coefficientRestriction Ω R (momentum R i f) +
    (Complex.I * (r i : ℂ)) • coefficientRestriction Ω R f‖ ^ 2 = _
  rw [mul_smul, ← smul_add, norm_smul, Complex.norm_I, one_mul]

end HighDimensionalNeumannPolya.ComplexNeumann
