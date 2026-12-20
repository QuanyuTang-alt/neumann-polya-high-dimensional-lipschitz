module

public import HighDimensionalNeumannPolya.OriginalPolynomialPowerExpansion

/-! Exact classical expansions for the same test polynomial and kernel choices. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem KernelPath.scalar_close {α κ : Type*} (merge : α → α → α)
    (m : α → ℂ) (k : κ → ℂ) (hm : ∀ a b, m (merge a b) = m a * m b)
    (p : KernelPath α κ) (hp : p.letters ≠ []) :
    p.value m k = kernelWord m k (p.close merge) := by
  rw [KernelPath.word_close merge m k hm p hp]
  exact mul_comm _ _

theorem numeratorPathSum_scalar_pow (m : PositiveRetainedPowers → ℂ)
    (k : RadialKernelKind → ℂ) (hm : ∀ a b, m (a.combine b) = m a * m b)
    (n : ℕ) (hn : 0 < n) :
    numeratorPathSum m k ^ n =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
        kernelWord m k ((numeratorChoicePath ss).close PositiveRetainedPowers.combine))).sum := by
  rw [numeratorPathSum_pow m k hm n hn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ss hss
  have hlen := numeratorPowerChoices_length n ss hss
  have hs : ss ≠ [] := by intro h; rw [h, List.length_nil] at hlen; omega
  have hp : (numeratorChoicePath ss).letters ≠ [] := by
    have h := numeratorChoicePath_length_ge ss hs
    intro he
    rw [he, List.length_nil, hlen] at h
    omega
  rw [KernelPath.scalar_close _ m k hm _ hp]
  rfl

theorem originalPolynomial_scalar_power_expansion (q : ℝ[X]) (κ x : ℝ) :
    (rescaledRealTest q.eval κ x : ℂ) =
      ∑ n ∈ Finset.range (q.natDegree + 1),
        originalPolynomialPowerCoefficient q κ n * (x : ℂ) ^ n := by
  change Complex.ofReal (q.eval (x / κ ^ 2)) = _
  rw [Polynomial.eval_eq_sum_range (p := q) (x / κ ^ 2)]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    originalPolynomialPowerCoefficient, Complex.ofReal_inv, div_eq_mul_inv, mul_pow]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem originalPolynomial_scalar_high_power_expansion (q : ℝ[X])
    (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) (κ x : ℝ) :
    (rescaledRealTest q.eval κ x : ℂ) =
      ∑ n ∈ originalPolynomialDegrees q,
        originalPolynomialPowerCoefficient q κ n * (x : ℂ) ^ n := by
  rw [originalPolynomial_scalar_power_expansion]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro n hn hn'
  have hn2 : ¬ 2 ≤ n := by
    intro h
    exact hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with rfl | rfl <;>
    simp only [originalPolynomialPowerCoefficient, hq₀, hq₁,
      zero_mul, Complex.ofReal_zero]

variable {d : ℕ}

theorem fixedLowXClassicalValue_eq_scalarPathSum (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d) :
    (fixedLowXClassicalValue ε a t l R r ξ : ℂ) =
      numeratorPathSum
        (fun s => (s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R).symbol ξ)
        RadialKernelKind.freeScalar := by
  rw [numeratorPathSum_eq]
  simp only [RadialKernelKind.freeScalar, mul_one, mul_zero, zero_mul, add_zero,
    PositiveRetainedPowers.physicalSymbol, retainedRootPowers,
    retainedXRootPowers, retainedSquarePowers,
    physicalRetainedPowerSymbol_oneCutoff_value ε ha hδ hδt hl hR r hr]
  exact (fixedLowXReferenceSymbol_value ε ha hδ hδt hl hR r hr ξ).symm

theorem rawRetainedClassicalValue_eq_scalarPathSum {a : ℝ} (ha : 0 < a)
    (R : ℝ) (ξ : Point d) :
    (rawRetainedClassicalValue a R ξ : ℂ) =
      numeratorPathSum
        (fun s => ((s.radialProfile ha R).symbol 0).symbol ξ)
        RadialKernelKind.freeScalar := by
  rw [numeratorPathSum_eq]
  simp only [RadialKernelKind.freeScalar, mul_one, mul_zero, zero_mul, add_zero,
    PositiveRetainedPowers.radialProfile, retainedRootPowers,
    retainedXRootPowers, retainedSquarePowers, rawRetainedRadialProfile,
    retainedNumeratorProfile, fixedLowXRootPowers, fixedLowXXRootPowers,
    fixedLowXSquarePowers, CompactRadialProfile.symbol, radialWeightSymbol,
    rawRetainedClassicalValue, pow_zero, pow_one]
  push_cast
  ring

theorem fixedLowXClassicalValue_pow_paths (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (n : ℕ) (hn : 0 < n) (ξ : Point d) :
    (fixedLowXClassicalValue ε a t l R r ξ : ℂ) ^ n =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
        kernelWord
          (fun s => (s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R).symbol ξ)
          RadialKernelKind.freeScalar
          ((numeratorChoicePath ss).close PositiveRetainedPowers.combine))).sum := by
  rw [fixedLowXClassicalValue_eq_scalarPathSum ε ha hδ hδt hl hR r hr]
  exact numeratorPathSum_scalar_pow _ _ (fun s w =>
    physicalRetainedPowerSymbol_mul ε ha (hδ.trans_le hδt) hl r hr R s.powers w.powers ξ) n hn

theorem rawRetainedClassicalValue_pow_paths {a : ℝ} (ha : 0 < a) (R : ℝ)
    (n : ℕ) (hn : 0 < n) (ξ : Point d) :
    (rawRetainedClassicalValue a R ξ : ℂ) ^ n =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
        kernelWord (fun s => ((s.radialProfile ha R).symbol 0).symbol ξ)
          RadialKernelKind.freeScalar
          ((numeratorChoicePath ss).close PositiveRetainedPowers.combine))).sum := by
  rw [rawRetainedClassicalValue_eq_scalarPathSum ha R]
  exact numeratorPathSum_scalar_pow _ _ (fun s w => s.radialSymbol_mul w ha R 0 ξ) n hn

end HighDimensionalNeumannPolya
