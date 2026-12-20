module

public import HighDimensionalNeumannPolya.FixedProductPositionBounds

/-!
Actual two-kernel trace pairing of supported q P and q_tau P operators.
Both Hilbert--Schmidt estimates are proved before invoking the trace;
the resulting pairing is bounded by the relative heat mass.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem hilbertSchmidt_same_bound_trace_le {A B : H →L[ℂ] H} {K V : ℝ}
    (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hA : hilbertSchmidtSq A ≤ ENNReal.ofReal (K * V))
    (hB : hilbertSchmidtSq B ≤ ENNReal.ofReal (K * V)) :
    IsTraceClass (A.adjoint * B) ∧ ‖operatorTrace (A.adjoint * B)‖ ≤ K * V := by
  have hAhs : IsHilbertSchmidt A := hA.trans_lt ENNReal.ofReal_lt_top
  have hBhs : IsHilbertSchmidt B := hB.trans_lt ENNReal.ofReal_lt_top
  have hTC := hilbertSchmidt_mul_isTraceClass hAhs.adjoint hBhs
  have hnA := hilbertSchmidtNorm_le_sqrt_product hK
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hK hV) hA)
  have hnB := hilbertSchmidtNorm_le_sqrt_product hK
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hK hV) hB)
  refine ⟨hTC, ?_⟩
  apply ((norm_operatorTrace_le_traceNorm hTC).trans
    (traceNorm_hilbertSchmidt_mul_le hAhs.adjoint hBhs)).trans
  rw [hilbertSchmidtNorm_adjoint]
  exact (mul_le_mul hnA hnB (hilbertSchmidtNorm_nonneg B)
    (mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg V))).trans_eq (by
      rw [← pow_two, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hV])

variable {d : ℕ}

theorem supportedSquareDamped_pairing_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t T C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    let Q := supportedSquarePositionOperator Ω hf hg hsf hsg
    let S := supportedDampedOperator Ω hτ hf hg hsf hsg
    let K := (C * D) ^ 2 * frozenOverlapMassBound ε (2 * (N + M)) T *
      displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2
    IsTraceClass (Q.adjoint * S) ∧
      operatorTrace (Q.adjoint * S) =
        ∫ ξ : Point d, ∫ η : Point d,
          ⟪supportedSquarePositionKernel Ω f g ξ η, supportedDampedKernel Ω τ f g ξ η⟫_ℂ ∧
      ‖operatorTrace (Q.adjoint * S)‖ ≤ K * relativeHeatMass Ω hfinite := by
  dsimp only
  let K := (C * D) ^ 2 * frozenOverlapMassBound ε (2 * (N + M)) T *
    displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (sq_nonneg _)
    (frozenOverlapMassBound_nonneg ε _ T)) (displacementGaussianHeatConstant_pos _ 2).le
  have hQ := supportedSquarePositionOperator_heat_le Ω hfinite hpos hd hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he
  have hS := supportedDampedOperator_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he
  have hQhs := hQ.trans_lt ENNReal.ofReal_lt_top
  have hShs := hS.trans_lt ENNReal.ofReal_lt_top
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hQhs hShs
    (supportedSquarePositionRow Ω hfinite hf hg hsf hsg)
    (supportedDampedRow Ω hfinite hτ hf hg hsf hsg) _ _
    (supportedSquarePositionOperator_rows Ω hfinite hf hg hsf hsg)
    (supportedDampedOperator_rows Ω hfinite hτ hf hg hsf hsg)
    (supportedSquarePositionRow_conj_kernel Ω hfinite hf hg hsf hsg)
    (supportedDampedRow_conj_kernel Ω hfinite hτ hf hg hsf hsg)
    (measurable_supportedSquarePositionKernel Ω hfinite hf hg)
    (measurable_supportedDampedKernel Ω hfinite τ hf hg)
  refine ⟨htrace.1, htrace.2, ?_⟩
  apply (hilbertSchmidt_same_bound_trace_le hK
    (relativeHeatMass_nonneg Ω hfinite hpos hd) ?_ ?_).2
  · simpa only [K, relativeHeatMass, mul_assoc] using hQ
  · simpa only [K, relativeHeatMass, mul_assoc] using hS

end HighDimensionalNeumannPolya
