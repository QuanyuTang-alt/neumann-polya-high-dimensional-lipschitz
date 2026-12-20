module

public import HighDimensionalNeumannPolya.DiagonalCutoffInterpolation
public import HighDimensionalNeumannPolya.OriginalCutoffLogIntegration

/-!
The principal trace logarithm of the actual finite diagonal sum is
integrated along its own two interpolation paths. There is one quantum
logarithm and one common denominator, not a sum of logarithms of the
individual diagonal terms.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def diagonalCutoffBaseTraceOperator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (w : FreeL2 d →L[ℂ] FreeL2 d) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨w * finiteDiagonalConjugation s (fun n => (v n).operator volume)
    (originalSignedNumerator Ω ε ha ht) * w,
    ((finiteDiagonalConjugation_isTraceClass s _
      (originalSignedNumerator_isTraceClass Ω hfinite ε ha ht)).comp_left w).comp_right w⟩

def diagonalCutoffDisplacementTraceOperator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (w : FreeL2 d →L[ℂ] FreeL2 d) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨w * finiteDiagonalConjugation s (fun n => (v n).operator volume)
    (originalCutoffDisplacementChange hf ε ha ht) * w,
    ((finiteDiagonalConjugation_isTraceClass s _
      (originalCutoffDisplacementChange_trace_zero hf hL hfinite ε ha ht).1
        ).comp_left w).comp_right w⟩

def diagonalCutoffOrdinaryTraceOperator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (w : FreeL2 d →L[ℂ] FreeL2 d) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨w * finiteDiagonalConjugation s (fun n => (v n).operator volume)
    (originalCutoffOrdinaryChange hf hL ε ha ht) * w,
    ((finiteDiagonalConjugation_isTraceClass s _
      (originalCutoffChanges_isTraceClass_and_selfAdjoint hf hL hfinite ε ha ht).2.2.1
        ).comp_left w).comp_right w⟩

theorem diagonalCutoffTraceOperator_segments
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (w : FreeL2 d →L[ℂ] FreeL2 d) (θ : ℝ) :
    let V := fun n => (v n).operator volume
    let T := diagonalCutoffBaseTraceOperator Ω hfinite ε ha ht s v w
    let U := diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha ht s v w
    let Y := diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha ht s v w
    (T + (θ : ℂ) • U).operator =
      w * finiteDiagonalConjugation s V (originalCutoffFirstSegment hf ε ha ht θ) * w ∧
    (T + U + (θ : ℂ) • Y).operator =
      w * finiteDiagonalConjugation s V (originalCutoffSecondSegment hf hL ε ha ht θ) * w ∧
    (T + U + Y).operator = w * diagonalOriginalCutoffNumerator hf hL ε ha ht s v * w := by
  have h := diagonalCutoffInterpolation_segments hf hL ε ha ht s v θ
  dsimp only at h ⊢
  rw [h.1, h.2.1, h.2.2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨rfl, rfl, rfl⟩

def diagonalCutoffTraceLogDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (w : FreeL2 d →L[ℂ] FreeL2 d) (Λ : ℝ) : ℂ :=
  let T := diagonalCutoffBaseTraceOperator Ω hfinite ε ha ht s v w
  let U := diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha ht s v w
  let Y := diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha ht s v w
  operatorTrace (TraceOperator.spectralLog (T + U + Y) Λ).operator -
    operatorTrace (TraceOperator.spectralLog T Λ).operator

theorem ordinary_diagonalCutoff_trace_log_difference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ) :
    let w := b.operator volume *
      (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε).operator volume
    let T := diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w
    let U := diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w
    let Y := diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w
    diagonalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) s v w Λ =
      -(Λ⁻¹ : ℂ) * ((∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel T U Λ θ) +
        ∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel (T + U) Y Λ θ) := by
  let w := b.operator volume *
    (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε).operator volume
  apply TraceOperator.trace_spectralLog_two_segments _ _ _ hΛ
  · intro θ _hθ q _hq
    rw [(diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w θ).1]
    exact (ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
      r hr j hσ hu huε b hb hbreal hang _
        (diagonalCutoffInterpolation_fixed hf hL hfinite ε ha
          (hδ.trans_le hδt) s v hv θ).2.1).1
  · intro θ _hθ q _hq
    rw [(diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w θ).2.1]
    exact (ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
      r hr j hσ hu huε b hb hbreal hang _
        (diagonalCutoffInterpolation_fixed hf hL hfinite ε ha
          (hδ.trans_le hδt) s v hv θ).2.2.2).1

theorem central_diagonalCutoff_trace_log_difference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hdim : 0 < d)
    {a δ t z u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hz : 0 ≤ z) (hz2 : z ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hz r hr u).operator volume
    let T := diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w
    let U := diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w
    let Y := diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w
    diagonalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) s v w Λ =
      -(Λ⁻¹ : ℂ) * ((∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel T U Λ θ) +
        ∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel (T + U) Y Λ θ) := by
  let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hz r hr u).operator volume
  apply TraceOperator.trace_spectralLog_two_segments _ _ _ hΛ
  · intro θ _hθ q _hq
    rw [(diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w θ).1]
    exact (centralFixedNumerator_weighted_resolvent ε hdim hδ hδt hz hz2 hε hu hu2
      r hr b hb hbreal hang _ (diagonalCutoffInterpolation_fixed hf hL hfinite ε ha
        (hδ.trans_le hδt) s v hv θ).2.1).1
  · intro θ _hθ q _hq
    rw [(diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
      (hδ.trans_le hδt) s v w θ).2.1]
    exact (centralFixedNumerator_weighted_resolvent ε hdim hδ hδt hz hz2 hε hu hu2
      r hr b hb hbreal hang _ (diagonalCutoffInterpolation_fixed hf hL hfinite ε ha
        (hδ.trans_le hδt) s v hv θ).2.2.2).1

end HighDimensionalNeumannPolya
