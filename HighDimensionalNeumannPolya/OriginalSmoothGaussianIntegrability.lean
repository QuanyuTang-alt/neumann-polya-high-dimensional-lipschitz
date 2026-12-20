module

public import HighDimensionalNeumannPolya.OriginalSmoothRelativeTrace

/-!
The original zero-shift radial smooth functional is Gaussian integrable
with the manuscript's actual exponential shift and denominator. A common
original test polynomial supplies the error; separate smooth trace class,
free integrability and measurability are established before subtraction.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem originalPolynomialPowerCoefficient_norm_le (q : ℝ[X]) {δ κ : ℝ}
    (hδ : 0 < δ) (hκ : δ ≤ κ) (n : ℕ) :
    ‖originalPolynomialPowerCoefficient q κ n‖ ≤ |q.coeff n| * δ⁻¹ ^ (2 * n) := by
  have hκpos := hδ.trans_le hκ
  have hi : κ⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hκ
  rw [originalPolynomialPowerCoefficient, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg κ)) n), ← inv_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hκpos.le) hi _)
    (abs_nonneg _)

theorem continuous_originalPolynomialPowerCoefficient {X : Type*} [TopologicalSpace X]
    (q : ℝ[X]) (n : ℕ) {κ : X → ℝ} (hκ : Continuous κ) (hκ₀ : ∀ y, κ y ≠ 0) :
    Continuous (fun y => originalPolynomialPowerCoefficient q (κ y) n) :=
  Complex.continuous_ofReal.comp (continuous_const.mul
    (((hκ.pow 2).inv₀ (fun y => pow_ne_zero 2 (hκ₀ y))).pow n))

variable {d : ℕ}

theorem originalPolynomialGaussianTerm_integrable (ε : ℝ≥0) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (q : ℝ[X]) (n : ℕ) :
    Integrable (fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
      originalPolynomialPowerCoefficient q (gaussianFrozenDenominator ε t r y) n)
        (relativeGaussian d) := by
  let C := |q.coeff n| * δ⁻¹ ^ (2 * n)
  have hD := gaussianFrozenDenominator_ge ε hδt r hr
  have hD₀ : ∀ y, gaussianFrozenDenominator ε t r y ≠ 0 :=
    fun y => (hδ.trans_le (hD y)).ne'
  have hc := continuous_originalPolynomialPowerCoefficient q n
    (continuous_gaussianFrozenDenominator ε t r) hD₀
  have he : Continuous (fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.add (contDiff_physicalRegularization ε (n := 1)).continuous))
  have hi : Integrable (fun y : Point d => C * Real.exp (t + physicalRegularization ε y))
      (relativeGaussian d) := by
    simpa only [physicalRegularization] using
      (integrable_relativeGaussian_exp_shift_regularization (d := d) ε t).const_mul C
  apply hi.mono' (he.mul hc).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left
      (originalPolynomialPowerCoefficient_norm_le q hδ (hD y) n)
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem rawOriginalPolynomial_Gaussian_weighted_integrable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (ε : ℝ≥0) {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (R : ℝ) (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) :
    Integrable (fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
      originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
        (rawRetainedClassicalValue a R) q.eval (gaussianFrozenDenominator ε t r y))
          (relativeGaussian d) := by
  simp_rw [(rawRetainedNumerator_originalPolynomial_relativeTrace_paths Ω hfinite ha R τ hτ
    q hq₀ hq₁ _).2, Finset.mul_sum, ← mul_assoc]
  exact integrable_finsetSum _ (fun n _ =>
    (originalPolynomialGaussianTerm_integrable ε hδ hδt r hr q n).mul_const _)

theorem uniform_rawOriginalSmooth_Gaussian_weighted_integrable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ _hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
        (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          AEStronglyMeasurable (fun y => originalTestRelativeTrace Ω
            (rawRetainedNumerator Ω ha R τ hτ) (rawRetainedClassicalValue a R)
              f (gaussianFrozenDenominator ε t r y)) (relativeGaussian d) ∧
          Integrable (fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) *
            originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
              (rawRetainedClassicalValue a R) f (gaussianFrozenDenominator ε t r y))
                (relativeGaussian d) := by
  let u := rawRetainedRootProfile ha R
  let w := rawRetainedXRootProfile ha R
  let k := rawRetainedSquareProfile ha R
  obtain ⟨DS, hDS⟩ := uniform_originalSmooth_isTraceClass hf hf₀ hf₁
    ε ha hδ hT hR τ hτ
  obtain ⟨DP, hDP⟩ := exists_commonOriginalPolynomial_Gaussian_weighted_approximation
    hf ε ha hδ hT hR u w k τ hτ
  obtain ⟨q, hqjets, hq⟩ := hDP 1 (by norm_num)
  have hqzero := originalPolynomial_zeroCoefficients_of_jets q hf₀ hf₁ hqjets
  refine ⟨max DS DP, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT r hr
  have hdS := (le_max_left DS DP).trans hd
  have hdP := (le_max_right DS DP).trans hd
  have hsm := (hDS d hdS Ω hfinite hpos).2
  have hD := gaussianFrozenDenominator_ge ε hδt r hr
  have hD₀ : ∀ y, gaussianFrozenDenominator ε t r y ≠ 0 :=
    fun y => (hδ.trans_le (hD y)).ne'
  have hbc : radialThreeWeightClassicalValue (d := d) 0 u w k =
      rawRetainedClassicalValue a R := by
    funext ξ
    exact radialThreeWeightClassicalValue_eq_rawRetained ha R ξ
  have hb : Continuous (rawRetainedClassicalValue (d := d) a R) :=
    hbc ▸ continuous_radialThreeWeightClassicalValue (d := d) 0 u w k
  have hm := originalTestRelativeTrace_aestronglyMeasurable Ω
    (rawRetainedNumerator Ω ha R τ hτ)
    (radialThreeWeightNumerator_selfAdjoint Ω 0 u w k τ hτ) hb hf.continuous
    (continuous_gaussianFrozenDenominator ε t r) hD₀ (relativeGaussian d)
    (fun y => hsm _ (hD y))
  refine ⟨hm, ?_⟩
  have hip := rawOriginalPolynomial_Gaussian_weighted_integrable Ω hfinite ε ha hδ hδt
    R r hr τ hτ q hqzero.1 hqzero.2
  have herr := hq d hdP Ω hfinite hpos t hδt htT 0 (by norm_num) (by norm_num) r hr
  rw [hbc] at herr
  have hie : Integrable (fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
      originalPolynomialRelativeDifference Ω (rawRetainedNumerator Ω ha R τ hτ)
        (rawRetainedClassicalValue a R) f q (gaussianFrozenDenominator ε t r y))
          (relativeGaussian d) := by
    simpa only [u, w, k, rawRetainedNumerator, physicalRegularization] using herr.2.2.1
  have he (y : Point d) :
      originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
        (rawRetainedClassicalValue a R) f (gaussianFrozenDenominator ε t r y) =
      originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
        (rawRetainedClassicalValue a R) q.eval (gaussianFrozenDenominator ε t r y) -
      originalPolynomialRelativeDifference Ω (rawRetainedNumerator Ω ha R τ hτ)
        (rawRetainedClassicalValue a R) f q (gaussianFrozenDenominator ε t r y) := by
    have hsub := originalTestRelativeTrace_polynomial_sub Ω (rawRetainedNumerator Ω ha R τ hτ)
      (rawRetainedClassicalValue a R) f q (gaussianFrozenDenominator ε t r y)
      (rawRetainedNumerator_originalPolynomial_trace_paths Ω hfinite ha R τ hτ
        q hqzero.1 hqzero.2 _).1 (hsm _ (hD y))
      (rawRetainedClassical_originalTest_integrable ha R q.continuous
        ((q.coeff_zero_eq_eval_zero).symm.trans hqzero.1) _)
      (rawRetainedClassical_originalTest_integrable ha R hf.continuous hf₀ _)
    rw [← hsub]
    ring
  have hi := hip.sub hie
  simp_rw [he, mul_sub]
  exact hi

end HighDimensionalNeumannPolya
