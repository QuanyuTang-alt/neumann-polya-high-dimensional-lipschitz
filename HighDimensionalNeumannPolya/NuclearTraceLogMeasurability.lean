module

public import HighDimensionalNeumannPolya.LogarithmicBoundaryIntegration
public import HighDimensionalNeumannPolya.OriginalQuantumTraceBoundary
public import HighDimensionalNeumannPolya.OrdinaryQuantumExceptionalSet

/-!
Actual nuclear logarithmic traces are continuous at analytic parameters
with positive resolvent units. This gives their strong measurability on
compact real supports and the density boundary integral limit.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuousAt_nuclearTraceLog {A : ℂ → TraceOperator H H} {w : ℂ}
    (hA : ContinuousAt A w) {Λ : ℝ} (hΛ : 0 < Λ)
    (hu : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • (A w).operator)) :
    ContinuousAt (fun z => operatorTrace (TraceOperator.spectralLog (A z) Λ).operator) w := by
  have hs : ∀ q ∈ Icc (0 : ℝ) 1, IsUnit (1 - (q : ℂ) •
      ((Λ⁻¹ : ℂ) • (A w).operator)) := by
    intro q hq
    simpa only [Complex.ofReal_inv] using
      resolvent_segment_isUnit_of_positive_resolvents _
        (positive_resolvents_real_smul (A w).operator hu (inv_pos.mpr hΛ)) hq.1
  exact (TraceOperator.trace (H := H)).continuous.continuousAt.comp
    ((TraceOperator.differentiableAt_spectralLog (A w) Λ hs).continuousAt.comp hA)

theorem continuousOn_real_nuclearTraceLog_im
    {A : ℂ → TraceOperator H H} {K : Set ℝ} {u Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ s ∈ K, ContinuousAt A ((s : ℂ) + Complex.I * u))
    (hu : ∀ s ∈ K, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (A ((s : ℂ) + Complex.I * u)).operator)) :
    ContinuousOn (fun s : ℝ => (operatorTrace
      (TraceOperator.spectralLog (A ((s : ℂ) + Complex.I * u)) Λ).operator).im) K := by
  intro s hs
  have hg : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  exact ((Complex.continuous_im.continuousAt.comp
    (continuousAt_nuclearTraceLog (hA s hs) hΛ (hu s hs))).comp
      (f := fun s : ℝ => (s : ℂ) + Complex.I * u) hg.continuousAt).continuousWithinAt

theorem tendsto_nuclearTraceLog_density_integral
    {A : ℂ → TraceOperator H H} {K : Set ℝ} {Λ : ℝ} {ρ f : ℝ → ℝ}
    (hK : IsCompact K) (hΛ : 0 < Λ) (hρ : IntegrableOn ρ K)
    (hbound : ∃ M : ℝ, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      |(operatorTrace (TraceOperator.spectralLog
        (A ((s : ℂ) + Complex.I * u)) Λ).operator).im| ≤ M)
    (hA : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ContinuousAt A ((s : ℂ) + Complex.I * u))
    (hu : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (A ((s : ℂ) + Complex.I * u)).operator))
    (hlim : ∀ᵐ s : ℝ ∂volume.restrict K, Tendsto
      (fun u : ℝ => (operatorTrace (TraceOperator.spectralLog
        (A ((s : ℂ) + Complex.I * u)) Λ).operator).im) (𝓝[>] 0) (𝓝 (f s))) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s * (operatorTrace
      (TraceOperator.spectralLog (A ((s : ℂ) + Complex.I * u)) Λ).operator).im)
      (𝓝[>] 0) (𝓝 (∫ s in K, ρ s * f s)) := by
  obtain ⟨M, hb⟩ := hbound
  apply tendsto_density_integral_of_uniform_bound (M := M) hρ _ _ hlim
  · filter_upwards [hA, hu] with u ha hr
    exact (continuousOn_real_nuclearTraceLog_im hΛ ha hr).aestronglyMeasurable
      hK.isClosed.measurableSet
  · filter_upwards [hb] with u hb
    have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K :=
      self_mem_ae_restrict hK.isClosed.measurableSet
    exact hmem.mono fun s hs => hb s hs

open NeumannProduct (Point)
open ComplexNeumann
open TopologicalSpace

variable {d : ℕ}

theorem centralSignedAnalyticFamily_upper_nuclear_analyticAt
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) :
    AnalyticAt ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b) ((s : ℂ) + Complex.I * u) := by
  have h := centralLocalizedAnalyticFamily_analyticAt ε t r b hδ (by
    intro ξ
    have hh := compactOriginalCentral_re_lower (originalAnalyticFrequencySet ε t)
      ε hδ hδt hs r hr u ξ
    simpa only [compactOriginalCentral_apply] using hh)
  exact TraceOperator.analyticAt_localizedSandwich _ h h

end HighDimensionalNeumannPolya
