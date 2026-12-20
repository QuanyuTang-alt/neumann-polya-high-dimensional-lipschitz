module

public import HighDimensionalNeumannPolya.NuclearLogAffineIntegration
public import HighDimensionalNeumannPolya.OriginalCutoffInterpolation

/-!
The manuscript's actual two cutoff paths, as nuclear operators. Both
continued models supply their own positive-threshold resolvents, so the
principal logarithm can be integrated to the literal cutoff endpoint.
No resolvent or trace estimate is a premise of the continued identities.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def originalCutoffBaseTraceOperator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : FreeL2 d →L[ℂ] FreeL2 d) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨w * originalSignedNumerator Ω ε ha ht * w,
    ((originalSignedNumerator_isTraceClass Ω hfinite ε ha ht).comp_left w).comp_right w⟩

def originalCutoffDisplacementTraceOperator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : FreeL2 d →L[ℂ] FreeL2 d) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨w * originalCutoffDisplacementChange hf ε ha ht * w,
    (((originalCutoffChanges_isTraceClass_and_selfAdjoint hf hL hfinite ε ha ht).1
      ).comp_left w).comp_right w⟩

def originalCutoffOrdinaryTraceOperator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : FreeL2 d →L[ℂ] FreeL2 d) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨w * originalCutoffOrdinaryChange hf hL ε ha ht * w,
    (((originalCutoffChanges_isTraceClass_and_selfAdjoint hf hL hfinite ε ha ht).2.2.1
      ).comp_left w).comp_right w⟩

theorem originalCutoffTraceOperator_segments
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : FreeL2 d →L[ℂ] FreeL2 d) (θ : ℝ) :
    let T := originalCutoffBaseTraceOperator Ω hfinite ε ha ht w
    let U := originalCutoffDisplacementTraceOperator hf hL hfinite ε ha ht w
    let Y := originalCutoffOrdinaryTraceOperator hf hL hfinite ε ha ht w
    (T + (θ : ℂ) • U).operator = w * originalCutoffFirstSegment hf ε ha ht θ * w ∧
      (T + U + (θ : ℂ) • Y).operator =
        w * originalCutoffSecondSegment hf hL ε ha ht θ * w ∧
      (T + U + Y).operator = w * originalCutoffNumerator hf hL ε ha ht * w := by
  have he := originalCutoffInterpolation_sandwich hf hL ε ha ht w θ
  dsimp only
  refine ⟨he.1.symm, he.2.symm, ?_⟩
  have hend := (originalCutoffInterpolation_endpoints hf hL ε ha ht).2.2
  have he₁ := (originalCutoffInterpolation_sandwich hf hL ε ha ht w 1).2
  rw [hend, Complex.ofReal_one, one_smul] at he₁
  exact he₁.symm

def originalCutoffTraceLogDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : FreeL2 d →L[ℂ] FreeL2 d) (Λ : ℝ) : ℂ :=
  let T := originalCutoffBaseTraceOperator Ω hfinite ε ha ht w
  let U := originalCutoffDisplacementTraceOperator hf hL hfinite ε ha ht w
  let Y := originalCutoffOrdinaryTraceOperator hf hL hfinite ε ha ht w
  operatorTrace (TraceOperator.spectralLog (T + U + Y) Λ).operator -
    operatorTrace (TraceOperator.spectralLog T Λ).operator

theorem ordinary_originalCutoff_trace_log_difference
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
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    let w := b.operator volume *
      (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε).operator volume
    let T := originalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) w
    let U := originalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w
    let Y := originalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w
    originalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) w Λ =
      -(Λ⁻¹ : ℂ) * ((∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel T U Λ θ) +
        ∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel (T + U) Y Λ θ) := by
  let w := b.operator volume *
    (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε).operator volume
  apply TraceOperator.trace_spectralLog_two_segments _ _ _ hΛ
  · intro θ _hθ q _hq
    rw [(originalCutoffTraceOperator_segments hf hL hfinite ε ha (hδ.trans_le hδt) w θ).1]
    exact (ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
      r hr j hσ hu huε b hb hbreal hang _ (originalCutoffInterpolation_fixed_numerators
        hf hL hfinite ε ha (hδ.trans_le hδt) θ).2.1).1
  · intro θ _hθ q _hq
    rw [(originalCutoffTraceOperator_segments hf hL hfinite ε ha (hδ.trans_le hδt) w θ).2.1]
    exact (ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
      r hr j hσ hu huε b hb hbreal hang _ (originalCutoffInterpolation_fixed_numerators
        hf hL hfinite ε ha (hδ.trans_le hδt) θ).2.2.2).1

theorem central_originalCutoff_trace_log_difference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hdim : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
    let T := originalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) w
    let U := originalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w
    let Y := originalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w
    originalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) w Λ =
      -(Λ⁻¹ : ℂ) * ((∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel T U Λ θ) +
        ∫ θ : ℝ in 0..1, TraceOperator.spectralAffineTraceKernel (T + U) Y Λ θ) := by
  let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
  apply TraceOperator.trace_spectralLog_two_segments _ _ _ hΛ
  · intro θ _hθ q _hq
    rw [(originalCutoffTraceOperator_segments hf hL hfinite ε ha (hδ.trans_le hδt) w θ).1]
    exact (centralFixedNumerator_weighted_resolvent ε hdim hδ hδt hs hs2 hε hu hu2
      r hr b hb hbreal hang _ (originalCutoffInterpolation_fixed_numerators
        hf hL hfinite ε ha (hδ.trans_le hδt) θ).2.1).1
  · intro θ _hθ q _hq
    rw [(originalCutoffTraceOperator_segments hf hL hfinite ε ha (hδ.trans_le hδt) w θ).2.1]
    exact (centralFixedNumerator_weighted_resolvent ε hdim hδ hδt hs hs2 hε hu hu2
      r hr b hb hbreal hang _ (originalCutoffInterpolation_fixed_numerators
        hf hL hfinite ε ha (hδ.trans_le hδt) θ).2.2.2).1

end HighDimensionalNeumannPolya
