module

public import HighDimensionalNeumannPolya.RealFredholmExceptionalSet
public import HighDimensionalNeumannPolya.OriginalRealAnalyticFamily

/-!
The actual central quantum family has only countably many real
parameters in its active interval with a positive threshold in its
spectrum. All local analytic and upper-strip invertibility premises are
discharged from the original denominator and angular bounds.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

theorem upperBoundary_frequently {P : ℂ → Prop} (s : ℝ)
    (hP : ∀ᶠ u : ℝ in 𝓝[>] 0, P ((s : ℂ) + Complex.I * u)) :
    ∃ᶠ w in 𝓝 (s : ℂ), P w := by
  have hc : Continuous (fun u : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  have ht : Tendsto (fun u : ℝ => (s : ℂ) + Complex.I * u)
      (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ht.frequently hP.frequently

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem centralSignedAnalyticFamily_real_spectralException_countable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    {s ∈ Icc (0 : ℝ) 2 | (Λ : ℂ) ∈ spectrum ℂ
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        r b (s : ℂ)).operator}.Countable := by
  let A : ℂ → FreeL2 d →L[ℂ] FreeL2 d := fun w =>
    (Λ⁻¹ : ℂ) • (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b w).operator
  have hA (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) : AnalyticAt ℂ A (s : ℂ) := by
    convert (analyticAt_const (v := (Λ⁻¹ : ℂ))).smul
      (centralSignedAnalyticFamily_operator_analyticAt
        Ω hfinite ε ha hδ hδt hs.1 r hr b) using 1
  have htrace (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 2) : IsTraceClass (A (s : ℂ)) :=
    (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b (s : ℂ)).traceClass.smul _
  have hfreq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) :
      ∃ᶠ w in 𝓝 (s : ℂ), IsUnit (1 - A w) := by
    apply upperBoundary_frequently s
    have hu₂ : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 / 2 := by
      have hh : ∀ᶠ u : ℝ in 𝓝 0, u < 1 / 2 :=
        Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      exact hh.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hu₂] with u hu hu₂
    exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt hs.1 hs.2
      hΛ hε hu hu₂.le r hr b hb hbreal hangular).1
  apply (realFredholmExceptionalSet_countable hA htrace hfreq).mono
  intro s hs
  refine ⟨hs.1, fun hu => ?_⟩
  exact not_mem_spectrum_of_rescaled_unit _
    (by exact_mod_cast hΛ.ne') hu hs.2

theorem centralSignedAnalyticFamily_ae_real_not_mem_spectrum
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Icc (0 : ℝ) 2 → (Λ : ℂ) ∉ spectrum ℂ
      (centralSignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) r b (s : ℂ)).operator := by
  have hz := (centralSignedAnalyticFamily_real_spectralException_countable
    Ω hfinite ε hd ha hδ hδt hΛ hε r hr b hb hbreal hangular).measure_zero volume
  simpa only [ae_iff, not_imp, not_not] using hz

end HighDimensionalNeumannPolya
