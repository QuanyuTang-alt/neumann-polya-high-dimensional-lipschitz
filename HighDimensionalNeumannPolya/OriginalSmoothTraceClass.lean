module

public import HighDimensionalNeumannPolya.OriginalPolynomialPowerExpansion

/-!
Separate trace class for both original smooth functionals.
The proof uses the original polynomial approximation error and the exact
polynomial expansion. No trace class premise is imposed on the smooth test.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem originalPolynomial_zeroCoefficients_of_jets (q : ℝ[X]) {f : ℝ → ℝ}
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (hq : ∀ n ≤ 4, iteratedDeriv n q.eval 0 = iteratedDeriv n f 0) :
    q.coeff 0 = 0 ∧ q.coeff 1 = 0 := by
  apply originalPolynomial_coeff_zero_one
  · simpa only [iteratedDeriv_zero, hf₀] using hq 0 (by norm_num)
  · simpa only [iteratedDeriv_one, hf₁] using hq 1 (by norm_num)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem originalSmooth_isTraceClass_of_polynomial
    (A : H →L[ℂ] H) (f : ℝ → ℝ) (q : ℝ[X]) (κ : ℝ)
    (hq : IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A))
    (he : IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A -
      cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A)) :
    IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A) := by
  have h := hq.sub he
  have hid : (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A -
      (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A -
        cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A)) =
      cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A := by abel
  exact hid ▸ h

theorem uniform_originalSmooth_isTraceClass {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ _hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
        (∀ κ : ℝ, δ ≤ κ → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
          ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
          ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
          IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ))
            (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ))) ∧
        (∀ κ : ℝ, δ ≤ κ →
          IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ))
            (rawRetainedNumerator Ω ha R τ hτ))) := by
  let u := rawRetainedRootProfile ha R
  let w := rawRetainedXRootProfile ha R
  let k := rawRetainedSquareProfile ha R
  obtain ⟨D, hD⟩ := exists_commonOriginalPolynomial_relativeTrace_approximation
    hf ε ha hδ hT hR u w k τ hτ
  obtain ⟨q, hqjets, hq⟩ := hD 1 (by norm_num)
  have hqzero := originalPolynomial_zeroCoefficients_of_jets q hf₀ hf₁ hqjets
  refine ⟨D, ?_⟩
  intro d hd Ω hfinite hpos
  have herr := hq d hd Ω hfinite hpos
  constructor
  · intro κ hκ t hδt htT l hl hl2 r hr
    have hp := fixedLowXDampedNumerator_originalPolynomial_trace_paths Ω hfinite
      ε ha hδ hδt hl hR r hr τ hτ q hqzero.1 hqzero.2 κ
    exact originalSmooth_isTraceClass_of_polynomial _ f q κ hp.1
      (herr.1 κ hκ t hδt htT l hl hl2 r hr).1
  · intro κ hκ
    have hp := rawRetainedNumerator_originalPolynomial_trace_paths Ω hfinite ha R τ hτ
      q hqzero.1 hqzero.2 κ
    exact originalSmooth_isTraceClass_of_polynomial _ f q κ hp.1 (herr.2 κ hκ).1

end HighDimensionalNeumannPolya
