module

public import HighDimensionalNeumannPolya.OriginalScalarAnalyticFamily
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Prod

/-!
The literal classical level equalities are null after averaging in the
active parameter. Ordinary fibers are finite because the denominator is
a monic quartic. Central fibers are finite on the angular support, where
the central cutoff equals one; outside that support the numerator is zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 800000

def ordinaryBoundaryDenominator (Y v l m s : ℝ) : ℝ :=
  (Y + 2 * v * s + s ^ 2) ^ 2 + l * m

def centralBoundaryDenominator (Y m s : ℝ) : ℝ :=
  Y ^ 2 + s * m

theorem ordinaryDenominatorPolynomial_real (Y v l m s : ℝ) :
    ordinaryDenominatorPolynomial Y v l m (s : ℂ) =
      (ordinaryBoundaryDenominator Y v l m s : ℂ) := by
  unfold ordinaryDenominatorPolynomial ordinaryBoundaryDenominator
  push_cast
  rfl

theorem centralDenominatorPolynomial_real (Y m s : ℝ) :
    centralDenominatorPolynomial Y m (s : ℂ) =
      (centralBoundaryDenominator Y m s : ℂ) := by
  unfold centralDenominatorPolynomial centralBoundaryDenominator
  push_cast
  rfl

theorem finite_polynomial_rational_level (p : Polynomial ℝ) {n Λ : ℝ}
    (hΛ : Λ ≠ 0) (hp : Polynomial.C Λ * p - Polynomial.C n ≠ 0) :
    {s : ℝ | n / p.eval s = Λ}.Finite := by
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro s hs
  have hq : p.eval s ≠ 0 := by
    intro hz
    simp only [mem_ofPred_eq, hz, div_zero] at hs
    exact hΛ hs.symm
  have he := (div_eq_iff hq).mp hs
  change (Polynomial.C Λ * p - Polynomial.C n).eval s = 0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  rw [he, sub_self]

def ordinaryBoundaryPolynomial (Y v l m : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 4 + Polynomial.C (4 * v) * Polynomial.X ^ 3 +
    Polynomial.C (2 * Y + 4 * v ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (4 * Y * v) * Polynomial.X +
    Polynomial.C (Y ^ 2 + l * m)

theorem ordinaryBoundaryPolynomial_eval (Y v l m s : ℝ) :
    (ordinaryBoundaryPolynomial Y v l m).eval s =
      ordinaryBoundaryDenominator Y v l m s := by
  simp only [ordinaryBoundaryPolynomial, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  unfold ordinaryBoundaryDenominator
  ring

theorem finite_ordinary_scalar_level (Y v l m n : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    {s : ℝ | (n : ℂ) / ordinaryDenominatorPolynomial Y v l m (s : ℂ) =
      (Λ : ℂ)}.Finite := by
  have hp : Polynomial.C Λ * ordinaryBoundaryPolynomial Y v l m -
      Polynomial.C n ≠ 0 := by
    have h4 : (ordinaryBoundaryPolynomial Y v l m).coeff 4 = 1 := by
      simp only [ordinaryBoundaryPolynomial, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C]
      norm_num
    intro h
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff 4) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, h4,
      Polynomial.coeff_C, mul_one] at hc
    norm_num at hc
    exact hΛ hc
  convert finite_polynomial_rational_level (ordinaryBoundaryPolynomial Y v l m)
    (n := n) hΛ hp using 1
  ext s
  rw [mem_ofPred_eq, mem_ofPred_eq, ordinaryDenominatorPolynomial_real,
    ← Complex.ofReal_div, Complex.ofReal_inj, ordinaryBoundaryPolynomial_eval]

theorem finite_central_scalar_level (Y m n : ℝ) (hm : m ≠ 0)
    {Λ : ℝ} (hΛ : Λ ≠ 0) :
    {s : ℝ | (n : ℂ) / centralDenominatorPolynomial Y m (s : ℂ) =
      (Λ : ℂ)}.Finite := by
  let p : Polynomial ℝ := Polynomial.C (Y ^ 2) + Polynomial.X * Polynomial.C m
  have hp : Polynomial.C Λ * p - Polynomial.C n ≠ 0 := by
    have h1 : p.coeff 1 = m := by
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_C,
        Polynomial.coeff_X]
      norm_num
    intro h
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, h1,
      Polynomial.coeff_C] at hc
    norm_num at hc
    exact hc.elim hΛ hm
  convert finite_polynomial_rational_level p (n := n) hΛ hp using 1
  ext s
  simp only [mem_ofPred_eq, centralDenominatorPolynomial_real, ← Complex.ofReal_div,
    Complex.ofReal_inj, p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, centralBoundaryDenominator]

variable {d : ℕ}

theorem ordinarySignedScalarAnalyticFamily_level_finite (ε : ℝ≥0)
    (a t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ) (b : Point d → ℝ)
    (ξ : Point d) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    {s : ℝ | ordinarySignedScalarAnalyticFamily ε a t l r j σ b (s : ℂ) ξ =
      (Λ : ℂ)}.Finite := by
  unfold ordinarySignedScalarAnalyticFamily signedScalarAnalyticFamily
    signedScalarAnalyticNumerator ordinaryFrozenDenominatorPolynomial
  dsimp only
  exact finite_ordinary_scalar_level (frozenDSymbol ε t r ξ)
    (σ * (physicalMomentum ξ j + r j)) l
    (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ))
    (b (physicalMomentum ξ) ^ 2 *
      physicalSignedScalarNumerator ε a t (physicalMomentum ξ)) hΛ

theorem centralSignedScalarAnalyticFamily_level_finite (ε : ℝ≥0) (hd : 0 < d)
    (a t : ℝ) (r : Point d) (b : Point d → ℝ)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (ξ : Point d) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    {s : ℝ | centralSignedScalarAnalyticFamily ε a t r b (s : ℂ) ξ =
      (Λ : ℂ)}.Finite := by
  by_cases hb : b (physicalMomentum ξ) = 0
  · have hΛC : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ
    have he : {s : ℝ | centralSignedScalarAnalyticFamily ε a t r b (s : ℂ) ξ =
        (Λ : ℂ)} = ∅ := by
      ext s
      simp [centralSignedScalarAnalyticFamily, signedScalarAnalyticFamily,
        signedScalarAnalyticNumerator, hb, Ne.symm hΛC]
    rw [he]
    exact finite_empty
  · unfold centralSignedScalarAnalyticFamily signedScalarAnalyticFamily
      signedScalarAnalyticNumerator centralFrozenDenominatorPolynomial
    dsimp only
    exact finite_central_scalar_level (frozenDSymbol ε t r ξ)
      (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ))
      (b (physicalMomentum ξ) ^ 2 *
        physicalSignedScalarNumerator ε a t (physicalMomentum ξ))
      (by rw [physicalCentralCutoff_eq_one_on_central hd _ (hang _ hb)]; norm_num) hΛ

theorem ordinarySignedScalarAnalyticFamily_ae_level_ne (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    {b : Point d → ℝ} (hb : Continuous b) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∀ᵐ s : ℝ ∂volume, ∀ᵐ ξ : Point d ∂volume,
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b (s : ℂ) ξ ≠
        (Λ : ℂ) := by
  have hm : Measurable (fun p : ℝ × Point d =>
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b (p.1 : ℂ) p.2) := by
    exact ((continuous_signedScalarAnalyticNumerator ε ha t hb).comp
      continuous_snd).measurable.div
        ((continuous_ordinaryFrozenDenominator_joint ε t l r j σ).comp
          (Complex.continuous_ofReal.prodMap continuous_id)).measurable
  apply (Measure.ae_ae_comm
    (hm (measurableSet_singleton (Λ : ℂ))).compl).mpr
  exact Filter.Eventually.of_forall fun ξ => by
    have hz := Set.Finite.measure_zero
      (ordinarySignedScalarAnalyticFamily_level_finite ε a t l r j σ b ξ hΛ) volume
    simpa only [ae_iff, not_not] using hz

theorem centralSignedScalarAnalyticFamily_ae_level_ne (ε : ℝ≥0) (hd : 0 < d)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (r : Point d)
    {b : Point d → ℝ} (hb : Continuous b)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∀ᵐ s : ℝ ∂volume, ∀ᵐ ξ : Point d ∂volume,
      centralSignedScalarAnalyticFamily ε a t r b (s : ℂ) ξ ≠ (Λ : ℂ) := by
  have hm : Measurable (fun p : ℝ × Point d =>
      centralSignedScalarAnalyticFamily ε a t r b (p.1 : ℂ) p.2) := by
    exact ((continuous_signedScalarAnalyticNumerator ε ha t hb).comp
      continuous_snd).measurable.div
        ((continuous_centralFrozenDenominator_joint ε t r).comp
          (Complex.continuous_ofReal.prodMap continuous_id)).measurable
  apply (Measure.ae_ae_comm
    (hm (measurableSet_singleton (Λ : ℂ))).compl).mpr
  exact Filter.Eventually.of_forall fun ξ => by
    have hz := Set.Finite.measure_zero
      (centralSignedScalarAnalyticFamily_level_finite ε hd a t r b hang ξ hΛ) volume
    simpa only [ae_iff, not_not] using hz

end HighDimensionalNeumannPolya
