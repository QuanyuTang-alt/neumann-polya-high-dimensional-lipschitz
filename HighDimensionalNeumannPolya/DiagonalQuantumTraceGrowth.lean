module

public import HighDimensionalNeumannPolya.DiagonalQuantumTraceBoundary
public import HighDimensionalNeumannPolya.NuclearUpperTraceLogBounds
public import HighDimensionalNeumannPolya.CompactTraceLogBounds

/-!
Local and compact-support upper bounds for the principal trace
logarithm of the whole diagonal operator, including real spectral
threshold equalities.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalAnalyticFamily_local_traceLog_growth
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l x σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) (hΛ : 0 < Λ) :
    HasLocalUpperTraceLogBounds (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b)
      (ordinaryUpperParameterStrip ε j) x Λ := by
  have hband : 0 < (ε : ℝ) * decayWeight j.val := mul_pos hεpos (decayWeight_pos _)
  have hh := ordinaryDiagonalAnalyticFamily_shifted_analyticAt Z s v ε
    hδ hδt hl hε hεδ r hr j hσ hx (le_refl 0) hband.le b
  apply localUpperTraceLogBounds_of_nuclear_analyticAt
    (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hh)
    (Eventually.of_forall fun y => ordinaryDiagonalAnalyticFamily_real_selfAdjoint
      Z hZ s v hv ε t l r j σ y b hbreal) hΛ
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u < ε * decayWeight j.val := by
      have hh : ∀ᶠ u : ℝ in 𝓝 0, u < ε * decayWeight j.val := Iio_mem_nhds hband
      exact hh.filter_mono nhdsWithin_le_nhds
    filter_upwards [hheight] with u hu
    change |((x : ℂ) + Complex.I * u).re| ≤ ε * decayWeight j.val ∧
      ((x : ℂ) + Complex.I * u).im ≤ ε * decayWeight j.val
    simpa using And.intro hx hu.le
  · intro w hw him R _hR
    have he : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
      apply Complex.ext <;> simp
    simpa only [he] using
      (ordinaryDiagonalAnalyticFamily_shifted_resolvent Z hZ s v hv ε (Λ := R)
        hδ hδt hl hl₂ hε hεδ r hr j hσ hw.1 him hw.2 b hb hbreal hang).1

theorem centralDiagonalAnalyticFamily_local_traceLog_growth
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t x Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx₂ : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) :
    HasLocalUpperTraceLogBounds (centralDiagonalAnalyticFamily Z s v ε t r b)
      centralUpperParameterStrip x Λ := by
  have hh := centralDiagonalAnalyticFamily_analyticAt Z s v ε hδ hδt hx r hr b 0
  apply localUpperTraceLogBounds_of_nuclear_analyticAt
    (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hh)
    (Eventually.of_forall fun y => centralDiagonalAnalyticFamily_real_selfAdjoint
      Z hZ s v hv ε t r y b hbreal) hΛ
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 / 2 := by
      have hh : ∀ᶠ u : ℝ in 𝓝 0, u < 1 / 2 :=
        Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      exact hh.filter_mono nhdsWithin_le_nhds
    filter_upwards [hheight] with u hu
    change 0 ≤ ((x : ℂ) + Complex.I * u).re ∧
      ((x : ℂ) + Complex.I * u).re ≤ 2 ∧ ((x : ℂ) + Complex.I * u).im ≤ 1 / 2
    simpa using And.intro hx (And.intro hx₂ hu.le)
  · intro w hw him R _hR
    have he : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
      apply Complex.ext <;> simp
    simpa only [he] using
      (centralDiagonalAnalyticFamily_resolvent Z hZ s v hv ε hd (Λ := R)
        hδ hδt hw.1 hw.2.1 hε him hw.2.2 r hr b hb hbreal hang).1

theorem ordinaryDiagonalAnalyticFamily_compact_traceLog_bounds
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ‖operatorTrace (TraceOperator.spectralLog (ordinaryDiagonalAnalyticFamily Z s v
        ε t l r j σ b ((x : ℂ) + Complex.I * u)) Λ).operator‖ ≤
          C * (1 + |Real.log u|) ∧
      |(operatorTrace (TraceOperator.spectralLog (ordinaryDiagonalAnalyticFamily Z s v
        ε t l r j σ b ((x : ℂ) + Complex.I * u)) Λ).operator).im| ≤ M := by
  obtain ⟨C, M, hC, hM, hbnd⟩ := compact_nuclear_traceLog_bounds hK
    (fun x hx => ordinaryDiagonalAnalyticFamily_local_traceLog_growth Z hZ s v hv ε
      hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ (hKsub x hx) b hb hbreal hang hΛ)
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
  refine ⟨C, M, hC, hM, ?_⟩
  filter_upwards [hbnd.filter_mono nhdsWithin_le_nhds, hheight, self_mem_nhdsWithin]
    with u hu hle hpos
  intro x hx
  apply hu x hx
  · change |((x : ℂ) + Complex.I * u).re| ≤ ε * decayWeight j.val ∧
      ((x : ℂ) + Complex.I * u).im ≤ ε * decayWeight j.val
    simpa using And.intro (hKsub x hx) hle
  · exact hpos

theorem centralDiagonalAnalyticFamily_compact_traceLog_bounds
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ‖operatorTrace (TraceOperator.spectralLog (centralDiagonalAnalyticFamily Z s v
        ε t r b ((x : ℂ) + Complex.I * u)) Λ).operator‖ ≤ C * (1 + |Real.log u|) ∧
      |(operatorTrace (TraceOperator.spectralLog (centralDiagonalAnalyticFamily Z s v
        ε t r b ((x : ℂ) + Complex.I * u)) Λ).operator).im| ≤ M := by
  obtain ⟨C, M, hC, hM, hbnd⟩ := compact_nuclear_traceLog_bounds hK
    (fun x hx => centralDiagonalAnalyticFamily_local_traceLog_growth Z hZ s v hv ε hd
      hδ hδt (hKsub hx).1 (hKsub hx).2 hε r hr b hb hbreal hang hΛ)
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  refine ⟨C, M, hC, hM, ?_⟩
  filter_upwards [hbnd.filter_mono nhdsWithin_le_nhds, hheight, self_mem_nhdsWithin]
    with u hu hle hpos
  intro x hx
  apply hu x hx
  · change 0 ≤ ((x : ℂ) + Complex.I * u).re ∧
      ((x : ℂ) + Complex.I * u).re ≤ 2 ∧ ((x : ℂ) + Complex.I * u).im ≤ 1 / 2
    simpa using And.intro (hKsub hx).1 (And.intro (hKsub hx).2 hle)
  · exact hpos

end HighDimensionalNeumannPolya
