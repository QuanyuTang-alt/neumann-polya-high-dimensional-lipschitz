module

public import HighDimensionalNeumannPolya.ConnectedRealFredholm
public import HighDimensionalNeumannPolya.CentralQuantumExceptionalSet
public import HighDimensionalNeumannPolya.OrdinaryRealAnalyticFamily
public import Mathlib.Topology.Order.IntermediateValue

/-!
Positive spectral thresholds occur at only countably many real
parameters of the actual ordinary quantum family. The initial
upper-strip resolvent at zero propagates along the original active
interval by the proved connected real Fredholm alternative.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_real_spectralException_countable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) {σ : ℝ} (hσ : |σ| = 1)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    {s ∈ Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val) |
      (Λ : ℂ) ∈ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b (s : ℂ)).operator}.Countable := by
  by_cases hε₀ : (ε : ℝ) = 0
  · apply (countable_singleton (0 : ℝ)).mono
    intro s hs
    have hs₀ : s = 0 := by
      have hh : 0 ≤ s ∧ s ≤ 0 := by
        simpa only [hε₀, zero_mul, neg_zero, mem_Icc] using hs.1
      exact le_antisymm hh.2 hh.1
    exact hs₀
  have hεpos : 0 < (ε : ℝ) := lt_of_le_of_ne ε.coe_nonneg (Ne.symm hε₀)
  have hband : 0 < ε * decayWeight j.val := mul_pos hεpos (decayWeight_pos j.val)
  let S : Set ℝ := Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val)
  let A : ℂ → FreeL2 d →L[ℂ] FreeL2 d := fun w =>
    (Λ⁻¹ : ℂ) • (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b w).operator
  have hA (s : ℝ) (hs : s ∈ S) : AnalyticAt ℂ A (s : ℂ) := by
    convert (analyticAt_const (v := (Λ⁻¹ : ℂ))).smul
      (ordinarySignedAnalyticFamily_operator_real_analyticAt Ω hfinite ε ha hδ
        hδt hl hε hεδ r hr j hσ (abs_le.mpr hs) b) using 1
  have htrace (s : ℝ) (_hs : s ∈ S) : IsTraceClass (A (s : ℂ)) :=
    (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b (s : ℂ)).traceClass.smul _
  have hfreq₀ : ∃ᶠ w in 𝓝 (0 : ℂ), IsUnit (1 - A w) := by
    apply upperBoundary_frequently 0
    have huε : ∀ᶠ u : ℝ in 𝓝[>] 0, u < ε * decayWeight j.val :=
      (show ∀ᶠ u : ℝ in 𝓝 0, u < ε * decayWeight j.val from
        Iio_mem_nhds hband).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, huε] with u hu huε
    simpa only [A, Complex.ofReal_zero, zero_add] using
      (ordinarySignedAnalyticFamily_resolvent Ω hfinite ε ha hδ hδt hl hl₂ hΛ
        hε hεδ r hr j hσ hu huε.le b hb hbreal hangular).1
  have hs₀ : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr hband.le, hband.le⟩
  apply (connectedRealFredholmExceptionalSet_countable isPreconnected_Icc
    hA htrace hs₀ hfreq₀).mono
  intro s hs
  refine ⟨hs.1, fun hu => ?_⟩
  exact not_mem_spectrum_of_rescaled_unit _
    (by exact_mod_cast hΛ.ne') hu hs.2

theorem ordinarySignedAnalyticFamily_ae_real_not_mem_spectrum
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) {σ : ℝ} (hσ : |σ| = 1)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val) →
      (Λ : ℂ) ∉ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b (s : ℂ)).operator := by
  have hz := (ordinarySignedAnalyticFamily_real_spectralException_countable
    Ω hfinite ε ha hδ hδt hl hl₂ hΛ hε hεδ r hr j hσ b hb hbreal hangular).measure_zero
      volume
  simpa only [ae_iff, not_imp, not_not] using hz

end HighDimensionalNeumannPolya
