module

public import HighDimensionalNeumannPolya.DiagonalAnalyticFamilies
public import HighDimensionalNeumannPolya.OriginalSignedLogHolomorphy

/-! The principal logarithm of the whole diagonal family is holomorphic. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalAnalyticFamily_shifted_log_differentiable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l x u σ Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (fun z => TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b z) Λ)
        ((x : ℂ) + Complex.I * u) := by
  have hunit : ∀ R : ℝ, 0 < R →
      IsUnit (1 - (R⁻¹ : ℂ) • (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
        ((x : ℂ) + Complex.I * u)).operator) := by
    intro R _hR
    exact (ordinaryDiagonalAnalyticFamily_shifted_resolvent Z hZ s v hv ε hδ hδt hl hl2
      hε hεδ r hr j hσ hx hu huε b hb hbreal hang (Λ := R)).1
  apply (TraceOperator.differentiableAt_spectralLog _ Λ
    (fun _ hθ => scaled_resolvent_segment_isUnit _ hunit hΛ hθ.1)).comp
  exact (ordinaryDiagonalAnalyticFamily_shifted_analyticAt Z s v ε hδ hδt hl hε hεδ
    r hr j hσ hx hu.le huε b).differentiableAt

theorem centralDiagonalAnalyticFamily_log_differentiable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t x u Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    DifferentiableAt ℂ (fun z => TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z s v ε t r b z) Λ) ((x : ℂ) + Complex.I * u) := by
  have hunit : ∀ R : ℝ, 0 < R →
      IsUnit (1 - (R⁻¹ : ℂ) • (centralDiagonalAnalyticFamily Z s v ε t r b
        ((x : ℂ) + Complex.I * u)).operator) := by
    intro R _hR
    exact (centralDiagonalAnalyticFamily_resolvent Z hZ s v hv ε hd hδ hδt hx hx2
      hε hu hu2 r hr b hb hbreal hang (Λ := R)).1
  apply (TraceOperator.differentiableAt_spectralLog _ Λ
    (fun _ hθ => scaled_resolvent_segment_isUnit _ hunit hΛ hθ.1)).comp
  exact (centralDiagonalAnalyticFamily_analyticAt Z s v ε hδ hδt hx r hr b u).differentiableAt

theorem ordinaryDiagonalAnalyticFamily_shifted_traceLog_differentiable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l x u σ Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (fun z => operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b z) Λ).operator)
        ((x : ℂ) + Complex.I * u) :=
  (TraceOperator.trace (H := FreeL2 d)).differentiableAt.comp _
    (ordinaryDiagonalAnalyticFamily_shifted_log_differentiable Z hZ s v hv ε hδ hδt hl hl2 hΛ
      hε hεδ r hr j hσ hx hu huε b hb hbreal hang)

theorem centralDiagonalAnalyticFamily_traceLog_differentiable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t x u Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    DifferentiableAt ℂ (fun z => operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z s v ε t r b z) Λ).operator) ((x : ℂ) + Complex.I * u) :=
  (TraceOperator.trace (H := FreeL2 d)).differentiableAt.comp _
    (centralDiagonalAnalyticFamily_log_differentiable Z hZ s v hv ε hd hδ hδt hx hx2 hΛ
      hε hu hu2 r hr b hb hbreal hang)

end HighDimensionalNeumannPolya
