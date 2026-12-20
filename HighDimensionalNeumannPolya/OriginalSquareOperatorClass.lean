module

public import HighDimensionalNeumannPolya.SupportedSquareTraceClass
public import HighDimensionalNeumannPolya.RawUntruncatedDampingReplacement
public import HighDimensionalNeumannPolya.UntruncatedDampingReplacement

/-!
Trace class of both full original squared-position numerators.
These are the operators themselves, rather than smooth functions of them.
The literal displacement term has exactly zero trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frozenSupported_positionLocalized_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    (u : BoundedSymbol (Point d))
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    IsHilbertSchmidt (u.operator volume * positionProjection Ω) :=
  positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite u
    ((memLp_two_iff_integrable_sq_norm u.measurable.aestronglyMeasurable).mp
      (frozenSupported_memLp β t u hu))

theorem frozenSupported_threeWeightNumerator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    (u v : BoundedSymbol (Point d)) (K L : FreeL2 d →L[ℂ] FreeL2 d)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (hv : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → v.symbol ξ = 0)
    (hreal : ∀ ξ, (starRingEnd ℂ) (u.symbol ξ) = u.symbol ξ)
    (hL : IsTraceClass L) :
    IsTraceClass (threeWeightNumerator (positionProjection Ω)
      (u.operator volume) (v.operator volume) K L) := by
  have hVU := frozenSupported_positionSandwich_isTraceClass Ω hfinite β t v u hv hu
  have hUV := frozenSupported_positionSandwich_isTraceClass Ω hfinite β t u v hu hv
  have hUP := frozenSupported_positionLocalized_isHilbertSchmidt Ω hfinite β t u hu
  have hPU : IsHilbertSchmidt (positionProjection Ω * u.operator volume) := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      (positionProjection_selfAdjoint Ω).adjoint_eq,
      (BoundedSymbol.operator_selfAdjoint u volume hreal).adjoint_eq] using hUP.adjoint
  have hmiddle := hilbertSchmidt_mul_isTraceClass (hUP.comp_right K) hPU
  simpa only [threeWeightNumerator, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc] using ((hVU.add hUV).sub hmiddle).add hL

theorem rawUntruncatedSquareNumerator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ} (ha : 0 < a) :
    IsTraceClass (rawUntruncatedSquareNumerator Ω ha) := by
  have hs (z : FixedProductPowers) :
      ∀ ξ, frozenXSymbol (0 : ℝ≥0) ((d : ℝ) / 2) 0 ξ < 0 →
        (rawUntruncatedCoefficient ha z).symbol ξ = 0 :=
    supportedPolynomialBoundedSymbol_frozenSupported
      (contDiff_rawPhysicalConvexProduct ha 0 0 ⟨z, 0, 0⟩)
      (rawPhysicalConvexProduct_supported ha 0 0 ⟨z, 0, 0⟩)
  have hL := supportedSquarePositionOperator_trace_zero Ω hfinite
    (contDiff_rawPhysicalConvexProduct ha 0 0 ⟨fixedLowXRootPowers, 0, 0⟩)
    (contDiff_rawPhysicalConvexProduct ha 0 0 ⟨fixedLowXRootPowers, 0, 0⟩)
    (rawPhysicalConvexProduct_supported ha 0 0 ⟨fixedLowXRootPowers, 0, 0⟩)
    (rawPhysicalConvexProduct_supported ha 0 0 ⟨fixedLowXRootPowers, 0, 0⟩)
  exact frozenSupported_threeWeightNumerator_isTraceClass Ω hfinite 0 0
    (rawUntruncatedCoefficient ha fixedLowXRootPowers)
    (rawUntruncatedCoefficient ha fixedLowXXRootPowers) _ _ (hs _) (hs _)
    (fun _ => Complex.conj_ofReal _) hL.1

theorem fixedSquareNumerator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsTraceClass (fixedSquareNumerator Ω ε a ha t l ht hl r hr) := by
  have hs (z : FixedProductPowers) :
      ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 →
        (fixedProductWordSymbol ε a ha t l ht hl r hr z).symbol ξ = 0 :=
    supportedPolynomialBoundedSymbol_frozenSupported
      (contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j)
      (physicalFixedProduct_supported ε ha t l r z.m z.n z.j)
  have hL := supportedSquarePositionOperator_trace_zero Ω hfinite
    (contDiff_physicalFixedProduct ε ha ht hl r hr 0 0 1)
    (contDiff_physicalFixedProduct ε ha ht hl r hr 0 0 1)
    (physicalFixedProduct_supported ε ha t l r 0 0 1)
    (physicalFixedProduct_supported ε ha t l r 0 0 1)
  exact frozenSupported_threeWeightNumerator_isTraceClass Ω hfinite ε t
    (fixedProductWordSymbol ε a ha t l ht hl r hr fixedLowXRootPowers)
    (fixedProductWordSymbol ε a ha t l ht hl r hr fixedLowXXRootPowers) _ _ (hs _) (hs _)
    (fun _ => Complex.conj_ofReal _) hL.1

end HighDimensionalNeumannPolya
