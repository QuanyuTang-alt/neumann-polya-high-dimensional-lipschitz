module

public import HighDimensionalNeumannPolya.RetainedPathTraces
public import HighDimensionalNeumannPolya.CommonOriginalPolynomialApproximation

/-!
The original rescaled test polynomial is exactly a finite sum of actual
numerator powers. Its two zero jets remove all powers with fewer than two
kernels; no spectral cutoff remains in this identity.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def originalPolynomialDegrees (q : ℝ[X]) : Finset ℕ :=
  (Finset.range (q.natDegree + 1)).filter (fun n => 2 ≤ n)

def originalPolynomialPowerCoefficient (q : ℝ[X]) (κ : ℝ) (n : ℕ) : ℂ :=
  (q.coeff n * (κ ^ 2)⁻¹ ^ n : ℝ)

theorem originalPolynomial_coeff_zero_one (q : ℝ[X])
    (hq₀ : q.eval 0 = 0) (hq₁ : deriv q.eval 0 = 0) :
    q.coeff 0 = 0 ∧ q.coeff 1 = 0 := by
  refine ⟨(q.coeff_zero_eq_eval_zero).trans hq₀, ?_⟩
  have h : q.derivative.eval 0 = 0 := by simpa only [Polynomial.deriv] using hq₁
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at h
  simpa only [zero_add, Nat.cast_one, Nat.cast_zero, mul_one] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cfc_originalPolynomial_power_expansion (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (q : ℝ[X]) (κ : ℝ) :
    cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A =
      ∑ n ∈ Finset.range (q.natDegree + 1),
        originalPolynomialPowerCoefficient q κ n • A ^ n := by
  rw [← cfc_real_eq_complex (rescaledRealTest q.eval κ) hA]
  change cfc (fun x : ℝ => q.eval (x / κ ^ 2)) A = _
  rw [cfc_map_polynomial q (fun x : ℝ => x / κ ^ 2) A hA]
  have hc : cfc (fun x : ℝ => x / κ ^ 2) A = (κ ^ 2)⁻¹ • A := by
    simpa only [div_eq_mul_inv, mul_comm] using cfc_const_mul_id ((κ ^ 2)⁻¹) A hA
  rw [hc, Polynomial.aeval_eq_sum_range]
  simp_rw [smul_pow, smul_smul]
  apply Finset.sum_congr rfl
  intro n _
  exact (algebraMap_smul ℂ (q.coeff n * (κ ^ 2)⁻¹ ^ n) (A ^ n)).symm

theorem cfc_originalPolynomial_high_power_expansion (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A =
      ∑ n ∈ originalPolynomialDegrees q,
        originalPolynomialPowerCoefficient q κ n • A ^ n := by
  rw [cfc_originalPolynomial_power_expansion A hA q κ]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro n _ hn
  have hn2 : ¬ 2 ≤ n := by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨by assumption, h⟩)
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with rfl | rfl <;>
    simp only [originalPolynomialPowerCoefficient, hq₀, hq₁,
      zero_mul, Complex.ofReal_zero, zero_smul]

theorem cfc_originalPolynomial_trace_expansion (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) (ht : ∀ n, 2 ≤ n → IsTraceClass (A ^ n)) :
    IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A) ∧
      operatorTrace (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A) =
        ∑ n ∈ originalPolynomialDegrees q,
          originalPolynomialPowerCoefficient q κ n * operatorTrace (A ^ n) := by
  rw [cfc_originalPolynomial_high_power_expansion A hA q hq₀ hq₁ κ]
  have hsum := operatorTrace_finset_sum (originalPolynomialDegrees q)
    (fun n => originalPolynomialPowerCoefficient q κ n • A ^ n)
    (fun n hn => (ht n (Finset.mem_filter.mp hn).2).smul _)
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro n hn
  exact operatorTrace_smul (ht n (Finset.mem_filter.mp hn).2) _

variable {d : ℕ}

theorem fixedLowXDampedNumerator_originalPolynomial_trace_paths
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let m := fun s : PositiveRetainedPowers =>
      (s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R).operator volume
    let k := fun k : RadialKernelKind => k.operator Ω τ hτ
    IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A) ∧
      operatorTrace (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A) =
        ∑ n ∈ originalPolynomialDegrees q, originalPolynomialPowerCoefficient q κ n *
          ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
            operatorTrace (kernelWord m k ((numeratorChoicePath ss).close
              PositiveRetainedPowers.combine)))).sum := by
  dsimp only
  have ht := fixedLowXDampedNumerator_pow_trace_paths Ω hfinite ε ha hδ hδt hl hR r hr τ hτ
  have h := cfc_originalPolynomial_trace_expansion _
    (fixedLowXDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ)
    q hq₀ hq₁ κ (fun n hn => (ht n hn).1)
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro n hn
  rw [(ht n (Finset.mem_filter.mp hn).2).2]

theorem rawRetainedNumerator_originalPolynomial_trace_paths
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    let A := rawRetainedNumerator Ω ha R τ hτ
    let m := fun s : PositiveRetainedPowers => ((s.radialProfile ha R).symbol 0).operator volume
    let k := fun k : RadialKernelKind => k.operator Ω τ hτ
    IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A) ∧
      operatorTrace (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A) =
        ∑ n ∈ originalPolynomialDegrees q, originalPolynomialPowerCoefficient q κ n *
          ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
            operatorTrace (kernelWord m k ((numeratorChoicePath ss).close
              PositiveRetainedPowers.combine)))).sum := by
  dsimp only
  have ht := rawRetainedNumerator_pow_trace_paths Ω hfinite ha R τ hτ
  have h := cfc_originalPolynomial_trace_expansion (rawRetainedNumerator Ω ha R τ hτ)
    (radialThreeWeightNumerator_selfAdjoint Ω 0 (rawRetainedRootProfile ha R)
      (rawRetainedXRootProfile ha R) (rawRetainedSquareProfile ha R) τ hτ)
    q hq₀ hq₁ κ (fun n hn => (ht n hn).1)
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro n hn
  rw [(ht n (Finset.mem_filter.mp hn).2).2]

end HighDimensionalNeumannPolya
