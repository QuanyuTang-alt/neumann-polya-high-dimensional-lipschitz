module

public import HighDimensionalNeumannPolya.FiniteCommonSignMatrixLogGrowth
public import HighDimensionalNeumannPolya.RealFredholmExceptionalSet
public import HighDimensionalNeumannPolya.OriginalAlmostAnalyticBoundary

/-!
Actual signed finite matrix logarithmic boundaries under densities.
The singular real set is countable, hence null. Measurability and
uniform imaginary domination are proved from the actual matrix family.
Compact growth also discharges the almost-analytic correction.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

theorem finiteMatrix_commonSign_real_exception_countable
    {A : ℂ → H →L[ℂ] H} {K : Set ℝ}
    (hA : ∀ s ∈ K, AnalyticAt ℂ A (s : ℂ))
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h)
    (hcoer : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) :
    {s ∈ K | ¬IsUnit (A (s : ℂ))}.Countable := by
  have hB : ∀ s ∈ K, AnalyticAt ℂ (fun w => 1 - A w) (s : ℂ) :=
    fun s hs => analyticAt_const.sub (hA s hs)
  have ht : ∀ s ∈ K, IsTraceClass (1 - A (s : ℂ)) :=
    fun _ _ => isTraceClass_of_finiteDimensional_domain _
  have hf : ∀ s ∈ K, ∃ᶠ w in 𝓝 (s : ℂ), IsUnit (1 - (1 - A w)) := by
    intro s hs
    have he : ∀ᶠ u : ℝ in 𝓝[>] 0, IsUnit (1 - (1 - A ((s : ℂ) + Complex.I * u))) := by
      have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ h :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hh)).mono
          fun _ hu => hu.le
      filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
      obtain ⟨c, hc, he⟩ := hcoer u ⟨hup, hu⟩ s hs
      simpa only [sub_sub_cancel] using
        (signedImaginaryCoercivity_isUnit_inverse_norm_le _ hc hσ he).1
    exact (tendsto_realUpperPath s).frequently he.frequently
  simpa only [sub_sub_cancel] using realFredholmExceptionalSet_countable hB ht hf

theorem finiteMatrix_commonSign_density_traceLog_boundary
    {A : ℂ → H →L[ℂ] H} {K : Set ℝ} (hK : IsCompact K)
    (hA : ∀ s ∈ K, AnalyticAt ℂ A (s : ℂ))
    (hreal : ∀ s ∈ K, ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (A (t : ℂ)))
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h)
    (huA : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K,
      DifferentiableAt ℂ A ((s : ℂ) + Complex.I * u))
    (hcoer : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ s in K,
      ρ s * (finiteMatrixTraceLog (A ((s : ℂ) + Complex.I * u))).im) (𝓝[>] 0)
      (𝓝 (∫ s in K, ρ s *
        ((finiteMatrixNegativeCount (A (s : ℂ)) : ℝ) * (σ * Real.pi)))) := by
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ h :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hh)).mono
      fun _ hu => hu.le
  have hreg : ∀ᵐ s : ℝ ∂volume, s ∈ K → IsUnit (A (s : ℂ)) := by
    have he := (finiteMatrix_commonSign_real_exception_countable hA hσ hh hcoer).measure_zero volume
    simpa only [ae_iff, not_imp, not_not] using he
  apply tendsto_density_integral_of_uniform_bound
    (M := (Module.finrank ℂ H : ℝ) * Real.pi) hρ
  · filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
    have hcont : ContinuousOn (fun s : ℝ =>
        (finiteMatrixTraceLog (A ((s : ℂ) + Complex.I * u))).im) K := by
      apply continuousOn_im_upper_slice (F := fun z => finiteMatrixTraceLog (A z))
      intro s hs
      obtain ⟨c, hc, he⟩ := hcoer u ⟨hup, hu⟩ s hs
      exact finiteMatrix_commonSign_traceLog_differentiable (huA u ⟨hup, hu⟩ s hs) hc hσ he
    exact hcont.aestronglyMeasurable hK.measurableSet
  · filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
    filter_upwards [self_mem_ae_restrict hK.measurableSet] with s hs
    obtain ⟨c, hc, he⟩ := hcoer u ⟨hup, hu⟩ s hs
    exact finiteMatrix_commonSign_traceLog_abs_im_le _ hc hσ he
  · filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK.measurableSet] with s hs hmem
    apply finiteMatrix_commonSign_traceLog_boundary (hA s hmem) (hreal s hmem)
      (hs hmem) hσ (tendsto_realUpperPath s)
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
    exact hcoer u ⟨hup, hu⟩ s hmem

theorem finiteMatrix_commonSign_almostAnalytic_traceLog_boundary
    {A : ℂ → H →L[ℂ] H} {K : Set ℝ} (hK : IsCompact K)
    (hA : ∀ s ∈ K, AnalyticAt ℂ A (s : ℂ))
    (hreal : ∀ s ∈ K, ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (A (t : ℂ)))
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h)
    (huA : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K,
      DifferentiableAt ℂ A ((s : ℂ) + Complex.I * u))
    (hcoer : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im)
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) :
    Tendsto (fun u : ℝ => ∫ s in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        finiteMatrixTraceLog (A ((s : ℂ) + Complex.I * u))).im) (𝓝[>] 0)
      (𝓝 (∫ s in K, ρ s *
        ((finiteMatrixNegativeCount (A (s : ℂ)) : ℝ) * (σ * Real.pi)))) := by
  obtain ⟨C, _hC, hb⟩ := finiteMatrix_commonSign_compact_traceLog_growth hK hA hσ hh hcoer
  apply tendsto_im_almostAnalyticExtension_density_boundary
    (L := fun z => finiteMatrixTraceLog (A z)) hρ hχ hK hU hR N hcut _ hb
    (finiteMatrix_commonSign_density_traceLog_boundary hK hA hreal hσ hh huA hcoer
      (hρ.continuous.continuousOn.integrableOn_compact hK))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ h :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hh)).mono
      fun _ hu => hu.le
  filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
  have hγ : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  intro s hs
  obtain ⟨c, hc, he⟩ := hcoer u ⟨hup, hu⟩ s hs
  exact ((finiteMatrix_commonSign_traceLog_differentiable (huA u ⟨hup, hu⟩ s hs)
    hc hσ he).continuousAt.comp (f := fun s : ℝ => (s : ℂ) + Complex.I * u)
      hγ.continuousAt).continuousWithinAt

end HighDimensionalNeumannPolya
