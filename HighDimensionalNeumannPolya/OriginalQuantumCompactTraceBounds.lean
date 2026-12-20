module

public import HighDimensionalNeumannPolya.CompactTraceLogBounds

/-!
Uniform full and imaginary trace bounds on any compact real support
inside the admissible parameter interval of either original family.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_compact_traceLog_bounds
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖operatorTrace (TraceOperator.spectralLog (ordinarySignedAnalyticFamily Ω hfinite ε ha
          (hδ.trans_le hδt) l r j σ b ((s : ℂ) + Complex.I * u)) Λ).operator‖ ≤
        C * (1 + |Real.log u|) ∧
      |(operatorTrace (TraceOperator.spectralLog (ordinarySignedAnalyticFamily Ω hfinite ε ha
          (hδ.trans_le hδt) l r j σ b ((s : ℂ) + Complex.I * u)) Λ).operator).im| ≤ M := by
  obtain ⟨C, M, hC, hM, hbound⟩ := compact_nuclear_traceLog_bounds hK
    (fun s hs => ordinarySignedAnalyticFamily_local_traceLog_growth Ω hfinite ε ha hδ hδt
      hl hl₂ hεpos hε hεδ r hr j hσ (hKsub s hs) b hb hbreal hangular hΛ)
  have he : 0 < (ε : ℝ) * decayWeight j.val := mul_pos hεpos (decayWeight_pos _)
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds he)).mono
      fun _ h => h.le
  refine ⟨C, M, hC, hM, ?_⟩
  filter_upwards [hbound.filter_mono nhdsWithin_le_nhds, hheight, self_mem_nhdsWithin]
    with u hu hle hpos
  intro s hs
  apply hu s hs
  · change |((s : ℂ) + Complex.I * u).re| ≤ ε * decayWeight j.val ∧
      ((s : ℂ) + Complex.I * u).im ≤ ε * decayWeight j.val
    simpa using And.intro (hKsub s hs) hle
  · exact hpos

theorem centralSignedAnalyticFamily_compact_traceLog_bounds
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖operatorTrace (TraceOperator.spectralLog (centralSignedAnalyticFamily Ω hfinite ε ha
          (hδ.trans_le hδt) r b ((s : ℂ) + Complex.I * u)) Λ).operator‖ ≤
        C * (1 + |Real.log u|) ∧
      |(operatorTrace (TraceOperator.spectralLog (centralSignedAnalyticFamily Ω hfinite ε ha
          (hδ.trans_le hδt) r b ((s : ℂ) + Complex.I * u)) Λ).operator).im| ≤ M := by
  obtain ⟨C, M, hC, hM, hbound⟩ := compact_nuclear_traceLog_bounds hK
    (fun s hs => centralSignedAnalyticFamily_local_traceLog_growth Ω hfinite ε hd ha hδ hδt
      (hKsub hs).1 (hKsub hs).2 hε r hr b hb hbreal hangular hΛ)
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  refine ⟨C, M, hC, hM, ?_⟩
  filter_upwards [hbound.filter_mono nhdsWithin_le_nhds, hheight, self_mem_nhdsWithin]
    with u hu hle hpos
  intro s hs
  apply hu s hs
  · change 0 ≤ ((s : ℂ) + Complex.I * u).re ∧
      ((s : ℂ) + Complex.I * u).re ≤ 2 ∧ ((s : ℂ) + Complex.I * u).im ≤ 1 / 2
    simpa using And.intro (hKsub hs).1 (And.intro (hKsub hs).2 hle)
  · exact hpos

end HighDimensionalNeumannPolya
