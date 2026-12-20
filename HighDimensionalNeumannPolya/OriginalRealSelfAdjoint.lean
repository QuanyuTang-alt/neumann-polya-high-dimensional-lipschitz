module

public import HighDimensionalNeumannPolya.RealCompactMultipliers
public import HighDimensionalNeumannPolya.OriginalSignedAnalyticFamily
public import HighDimensionalNeumannPolya.ScalarBoundaryLevelSets

/-!
Both original signed analytic families are self-adjoint at real
parameters. These statements concern the literal compact multiplier
models, including their total extension outside the positive region.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinaryLocalizedAnalyticFamily_real_selfAdjoint
    (ε : ℝ≥0) (t l : ℝ) (r : Point d) (j : Fin d) (σ s : ℝ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (ordinaryLocalizedAnalyticFamily ε t l r j σ b (s : ℂ)) := by
  apply localizedCompactMultiplier_selfAdjoint volume _ _ b hb
  apply uniformInversePrincipalRoot_selfAdjoint
  intro ξ
  rw [compactOriginalOrdinary_apply, ordinaryFrozenDenominatorPolynomial,
    ordinaryDenominatorPolynomial_real]
  exact Complex.conj_ofReal _

theorem centralLocalizedAnalyticFamily_real_selfAdjoint
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (s : ℝ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (centralLocalizedAnalyticFamily ε t r b (s : ℂ)) := by
  apply localizedCompactMultiplier_selfAdjoint volume _ _ b hb
  apply uniformInversePrincipalRoot_selfAdjoint
  intro ξ
  rw [compactOriginalCentral_apply, centralFrozenDenominatorPolynomial,
    centralDenominatorPolynomial_real]
  exact Complex.conj_ofReal _

theorem ordinarySignedAnalyticFamily_real_selfAdjoint
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (l : ℝ) (r : Point d) (j : Fin d) (σ s : ℝ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ b
      (s : ℂ)).operator := by
  simp only [ordinarySignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalSignedTraceNumerator_operator]
  exact (originalSignedNumerator_selfAdjoint Ω ε ha ht).conjugate_self
    (ordinaryLocalizedAnalyticFamily_real_selfAdjoint ε t l r j σ s b hb)

theorem centralSignedAnalyticFamily_real_selfAdjoint
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (r : Point d) (s : ℝ) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (centralSignedAnalyticFamily Ω hfinite ε ha ht r b (s : ℂ)).operator := by
  simp only [centralSignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalSignedTraceNumerator_operator]
  exact (originalSignedNumerator_selfAdjoint Ω ε ha ht).conjugate_self
    (centralLocalizedAnalyticFamily_real_selfAdjoint ε t r s b hb)

end HighDimensionalNeumannPolya
