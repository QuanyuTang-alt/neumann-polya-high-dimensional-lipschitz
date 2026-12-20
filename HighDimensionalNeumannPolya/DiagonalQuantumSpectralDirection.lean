module

public import HighDimensionalNeumannPolya.DiagonalAnalyticFamilies
public import HighDimensionalNeumannPolya.OriginalRealSelfAdjoint
public import HighDimensionalNeumannPolya.OriginalEigenvalueSign

/-!
Real self-adjointness and the upper-strip spectral direction for the
whole finite diagonal sum of any fixed self-adjoint nuclear numerator.
These statements apply equally to the original and cutoff numerators.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalAnalyticFamily_real_selfAdjoint
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (t l : ℝ) (r : Point d) (j : Fin d) (σ x : ℝ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
      (x : ℂ)).operator := by
  simp only [ordinaryDiagonalAnalyticFamily, TraceOperator.localizedSandwich_operator]
  exact (diagonalTraceNumerator_selfAdjoint Z hZ s v hv).conjugate_self
    (ordinaryLocalizedAnalyticFamily_real_selfAdjoint ε t l r j σ x b hb)

theorem centralDiagonalAnalyticFamily_real_selfAdjoint
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (x : ℝ) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator := by
  simp only [centralDiagonalAnalyticFamily, TraceOperator.localizedSandwich_operator]
  exact (diagonalTraceNumerator_selfAdjoint Z hZ s v hv).conjugate_self
    (centralLocalizedAnalyticFamily_real_selfAdjoint ε t r x b hb)

theorem ordinaryDiagonalAnalyticFamily_shifted_eigenvalue_im_neg
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l x u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
      ((x : ℂ) + Complex.I * u)).operator f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  rw [ordinaryDiagonalAnalyticFamily_shifted_eq Z s v ε hδ hδt hl hε hεδ
    r hr j hσ hx hu.le huε b hb] at heigen
  rw [boundedSymbol_operator_mul_comm volume b] at heigen
  simp only [mul_assoc] at heigen
  rw [boundedSymbol_operator_mul_comm volume
    (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hx hu.le huε) b] at heigen
  refine originalAngular_eigenvalue_im_neg ε hδ (by positivity : 0 < 3 / 50 * δ * u)
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((x : ℂ) + Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ ((x : ℂ) + Complex.I * u))
    b (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hx hu.le huε) hb hbreal (fun _ => rfl) ?_ ?_ ?_
    (diagonalTraceNumerator Z s v).operator
    (diagonalTraceNumerator_selfAdjoint Z hZ s v hv) hf ?_ hz
  · exact fun ξ => ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl
      hε hεδ r ξ hr j hσ hx hu.le huε
  · intro ξ hξ
    exact (ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl hε hεδ
      r ξ hr j hσ hx hu.le huε).2 (hang ξ hξ.2)
  · exact fun ξ => ordinaryFrozenDenominator_shifted_norm_upper ε (hδ.trans_le hδt)
      hl hl₂ hε r ξ hr j hσ hx hu.le huε
  · simpa only [diagonalTraceNumerator_operator, mul_assoc] using heigen

theorem centralDiagonalAnalyticFamily_eigenvalue_im_neg
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t x u : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx₂ : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (centralDiagonalAnalyticFamily Z s v ε t r b
      ((x : ℂ) + Complex.I * u)).operator f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  rw [centralDiagonalAnalyticFamily_eq Z s v ε hδ hδt hx r hr b u hb] at heigen
  rw [boundedSymbol_operator_mul_comm volume b] at heigen
  simp only [mul_assoc] at heigen
  rw [boundedSymbol_operator_mul_comm volume
    (centralUpperInverseRootSymbol ε hδ hδt hx r hr u) b] at heigen
  refine originalAngular_eigenvalue_im_neg ε hδ hu
    (fun ξ => centralFrozenDenominatorPolynomial ε t r ξ ((x : ℂ) + Complex.I * u))
    (measurable_centralFrozenDenominator ε t r ((x : ℂ) + Complex.I * u))
    b (centralUpperInverseRootSymbol ε hδ hδt hx r hr u)
    hb hbreal (fun _ => rfl) ?_ ?_ ?_
    (diagonalTraceNumerator Z s v).operator
    (diagonalTraceNumerator_selfAdjoint Z hZ s v hv) hf ?_ hz
  · intro ξ
    have hh := centralFrozenDenominator_upper_re_lower ε t r ξ hx u
    have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
    nlinarith only [hh, hY, hδ]
  · intro ξ hξ
    rw [centralFrozenDenominator_upper_im_on_central ε hd t r ξ (hang ξ hξ.2) x u]
  · exact fun ξ => centralFrozenDenominator_norm_upper ε (hδ.trans_le hδt) hx hx₂
      (by rwa [abs_of_pos hu]) hε r ξ hr
  · simpa only [diagonalTraceNumerator_operator, mul_assoc] using heigen

end HighDimensionalNeumannPolya
