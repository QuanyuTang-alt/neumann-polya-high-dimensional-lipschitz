module

public import HighDimensionalNeumannPolya.NuclearLogDifferentiability
public import HighDimensionalNeumannPolya.OriginalSignedTraceLog

/-!
The quantum principal logarithms of both original families are
complex differentiable in nuclear norm at every admissible upper
parameter. Their traces are consequently holomorphic there.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceOperator

theorem differentiableAt_spectralLog (A : TraceOperator H H) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator))) :
    DifferentiableAt ℂ (fun B : TraceOperator H H => spectralLog B Λ) A :=
  (differentiableAt_logOneSub ((Λ⁻¹ : ℂ) • A) hA).comp A
    (differentiableAt_id.const_smul (Λ⁻¹ : ℂ))

theorem spectralLog_complex_scaling_differentiable (A : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    DifferentiableAt ℂ (fun z : ℂ => logOneSub (z⁻¹ • A)) (Λ : ℂ) := by
  have hz : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have hid : DifferentiableAt ℂ (fun z : ℂ => z) (Λ : ℂ) := differentiableAt_id
  have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹ • A) (Λ : ℂ) :=
    (hid.inv hz).smul_const A
  exact DifferentiableAt.comp (g := logOneSub) (f := fun z : ℂ => z⁻¹ • A) (Λ : ℂ)
    (differentiableAt_logOneSub ((Λ⁻¹ : ℂ) • A)
      (fun _ hs => scaled_resolvent_segment_isUnit A.operator hA hΛ hs.1)) hi

end TraceOperator

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_log_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (fun z =>
      TraceOperator.spectralLog (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b z) Λ) (Complex.I * u) := by
  apply (TraceOperator.differentiableAt_spectralLog _ Λ
    (ordinarySignedAnalyticFamily_log_segment Ω hfinite ε ha hδ hδt hl hl2 hΛ
      hε hεδ r hr j hσ hu huε b hb hbreal hangular)).comp
  exact ordinarySignedAnalyticFamily_differentiable Ω hfinite ε ha hδ hδt hl hε hεδ
    r hr j hσ hu huε b

theorem centralSignedAnalyticFamily_log_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    DifferentiableAt ℂ (fun z =>
      TraceOperator.spectralLog (centralSignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) r b z) Λ) ((s : ℂ) + Complex.I * u) := by
  apply (TraceOperator.differentiableAt_spectralLog _ Λ
    (centralSignedAnalyticFamily_log_segment Ω hfinite ε hd ha hδ hδt hs hs2 hΛ
      hε hu hu2 r hr b hb hbreal hangular)).comp
  exact centralSignedAnalyticFamily_differentiable Ω hfinite ε ha hδ hδt hs r hr b u

theorem ordinarySignedAnalyticFamily_traceLog_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (fun z =>
      operatorTrace (TraceOperator.spectralLog (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b z) Λ).operator) (Complex.I * u) :=
  (TraceOperator.trace (H := FreeL2 d)).differentiableAt.comp _
    (ordinarySignedAnalyticFamily_log_differentiable Ω hfinite ε ha hδ hδt hl hl2 hΛ
      hε hεδ r hr j hσ hu huε b hb hbreal hangular)

theorem centralSignedAnalyticFamily_traceLog_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    DifferentiableAt ℂ (fun z =>
      operatorTrace (TraceOperator.spectralLog (centralSignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) r b z) Λ).operator) ((s : ℂ) + Complex.I * u) :=
  (TraceOperator.trace (H := FreeL2 d)).differentiableAt.comp _
    (centralSignedAnalyticFamily_log_differentiable Ω hfinite ε hd ha hδ hδt hs hs2 hΛ
      hε hu hu2 r hr b hb hbreal hangular)

end HighDimensionalNeumannPolya
