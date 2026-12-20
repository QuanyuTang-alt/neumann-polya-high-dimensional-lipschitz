module

public import HighDimensionalNeumannPolya.DiagonalQuantumSpectralDirection
public import HighDimensionalNeumannPolya.CentralQuantumExceptionalSet

/-!
Positive threshold equalities for the whole diagonal families form
countable sets of real parameters. The shifted ordinary family keeps
its frozen translation fixed; the zero-width interval is included.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem centralDiagonalAnalyticFamily_real_spectralException_countable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    {x ∈ Icc (0 : ℝ) 2 | (Λ : ℂ) ∈ spectrum ℂ
      (centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator}.Countable := by
  let A : ℂ → FreeL2 d →L[ℂ] FreeL2 d := fun w =>
    (Λ⁻¹ : ℂ) • (centralDiagonalAnalyticFamily Z s v ε t r b w).operator
  have hA (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : AnalyticAt ℂ A (x : ℂ) := by
    have hh := TraceOperator.inclusion.analyticAt _
      |>.comp (centralDiagonalAnalyticFamily_analyticAt Z s v ε hδ hδt hx.1 r hr b 0)
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, A, Function.comp_def,
      Pi.smul_def', TraceOperator.inclusion_apply] using
      (analyticAt_const (v := (Λ⁻¹ : ℂ))).smul hh
  have htrace (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 2) : IsTraceClass (A (x : ℂ)) :=
    (centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).traceClass.smul _
  have hfreq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) :
      ∃ᶠ w in 𝓝 (x : ℂ), IsUnit (1 - A w) := by
    apply upperBoundary_frequently x
    have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 / 2 := by
      have hh : ∀ᶠ u : ℝ in 𝓝 0, u < 1 / 2 :=
        Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      exact hh.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hheight] with u hu hle
    exact (centralDiagonalAnalyticFamily_resolvent Z hZ s v hv ε hd (Λ := Λ)
      hδ hδt hx.1 hx.2 hε hu hle.le r hr b hb hbreal hang).1
  apply (realFredholmExceptionalSet_countable hA htrace hfreq).mono
  intro x hx
  exact ⟨hx.1, fun hu => not_mem_spectrum_of_rescaled_unit _
    (by exact_mod_cast hΛ.ne') hu hx.2⟩

theorem centralDiagonalAnalyticFamily_ae_real_not_mem_spectrum
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Icc (0 : ℝ) 2 → (Λ : ℂ) ∉ spectrum ℂ
      (centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator := by
  have hz := (centralDiagonalAnalyticFamily_real_spectralException_countable
    Z hZ s v hv ε hd hδ hδt hΛ hε r hr b hb hbreal hang).measure_zero volume
  simpa only [ae_iff, not_imp, not_not] using hz

theorem ordinaryDiagonalAnalyticFamily_real_spectralException_countable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    {x ∈ Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val) |
      (Λ : ℂ) ∈ spectrum ℂ
        (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b (x : ℂ)).operator}.Countable := by
  by_cases hε₀ : (ε : ℝ) = 0
  · apply (countable_singleton (0 : ℝ)).mono
    intro x hx
    have hh : 0 ≤ x ∧ x ≤ 0 := by
      simpa only [hε₀, zero_mul, neg_zero, mem_Icc] using hx.1
    exact le_antisymm hh.2 hh.1
  have hεpos : 0 < (ε : ℝ) := lt_of_le_of_ne ε.coe_nonneg (Ne.symm hε₀)
  have hband : 0 < ε * decayWeight j.val := mul_pos hεpos (decayWeight_pos j.val)
  let S : Set ℝ := Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val)
  let A : ℂ → FreeL2 d →L[ℂ] FreeL2 d := fun w =>
    (Λ⁻¹ : ℂ) • (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b w).operator
  have hA (x : ℝ) (hx : x ∈ S) : AnalyticAt ℂ A (x : ℂ) := by
    have hh := TraceOperator.inclusion.analyticAt _
      |>.comp (ordinaryDiagonalAnalyticFamily_shifted_analyticAt Z s v ε
        hδ hδt hl hε hεδ r hr j hσ (abs_le.mpr hx) (le_refl 0) hband.le b)
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, A, Function.comp_def,
      Pi.smul_def', TraceOperator.inclusion_apply] using
      (analyticAt_const (v := (Λ⁻¹ : ℂ))).smul hh
  have htrace (x : ℝ) (_hx : x ∈ S) : IsTraceClass (A (x : ℂ)) :=
    (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b (x : ℂ)).traceClass.smul _
  have hfreq (x : ℝ) (hx : x ∈ S) :
      ∃ᶠ w in 𝓝 (x : ℂ), IsUnit (1 - A w) := by
    apply upperBoundary_frequently x
    have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u < ε * decayWeight j.val := by
      have hh : ∀ᶠ u : ℝ in 𝓝 0, u < ε * decayWeight j.val := Iio_mem_nhds hband
      exact hh.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hheight] with u hu hle
    exact (ordinaryDiagonalAnalyticFamily_shifted_resolvent Z hZ s v hv ε
      (Λ := Λ) hδ hδt hl hl₂ hε hεδ r hr j hσ (abs_le.mpr hx) hu hle.le
      b hb hbreal hang).1
  apply (realFredholmExceptionalSet_countable hA htrace hfreq).mono
  intro x hx
  exact ⟨hx.1, fun hu => not_mem_spectrum_of_rescaled_unit _
    (by exact_mod_cast hΛ.ne') hu hx.2⟩

theorem ordinaryDiagonalAnalyticFamily_ae_real_not_mem_spectrum
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val) →
      (Λ : ℂ) ∉ spectrum ℂ
        (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b (x : ℂ)).operator := by
  have hz := (ordinaryDiagonalAnalyticFamily_real_spectralException_countable
    Z hZ s v hv ε hδ hδt hl hl₂ hΛ hε hεδ r hr j hσ b hb hbreal hang).measure_zero volume
  simpa only [ae_iff, not_imp, not_not] using hz

end HighDimensionalNeumannPolya
