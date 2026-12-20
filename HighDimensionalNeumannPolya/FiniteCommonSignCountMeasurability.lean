module

public import HighDimensionalNeumannPolya.FiniteCommonSignMatrixDensityBoundary
public import HighDimensionalNeumannPolya.FiniteNegativeCountOrder

/-!
Actual finite negative counts are almost everywhere strongly measurable
on signed analytic averaging lines. This follows from their actual
matrix logarithmic boundary outside the countable singular set.
Their dimension bound gives integrability under any integrable density.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

theorem finiteMatrix_commonSign_negativeCount_aestronglyMeasurable
    {A : ℂ → H →L[ℂ] H} {K : Set ℝ} (hK : IsCompact K)
    (hA : ∀ s ∈ K, AnalyticAt ℂ A (s : ℂ))
    (hreal : ∀ s ∈ K, ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (A (t : ℂ)))
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h)
    (huA : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K,
      DifferentiableAt ℂ A ((s : ℂ) + Complex.I * u))
    (hcoer : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) :
    AEStronglyMeasurable (fun s : ℝ =>
      (finiteMatrixNegativeCount (A (s : ℂ)) : ℝ)) (volume.restrict K) := by
  let F := fun (u s : ℝ) => if u ∈ Ioc (0 : ℝ) h then
    (finiteMatrixTraceLog (A ((s : ℂ) + Complex.I * u))).im else 0
  have hF : ∀ u, AEStronglyMeasurable (F u) (volume.restrict K) := by
    intro u
    by_cases hu : u ∈ Ioc (0 : ℝ) h
    · have hc : ContinuousOn (fun s : ℝ =>
          (finiteMatrixTraceLog (A ((s : ℂ) + Complex.I * u))).im) K := by
        apply continuousOn_im_upper_slice (F := fun z => finiteMatrixTraceLog (A z))
        intro s hs
        obtain ⟨c, hc, he⟩ := hcoer u hu s hs
        exact finiteMatrix_commonSign_traceLog_differentiable (huA u hu s hs) hc hσ he
      simpa only [F, ite_eq_left hu] using hc.aestronglyMeasurable hK.measurableSet
    · simpa only [F, ite_eq_right hu] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : ℝ))
          (volume.restrict K))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc (0 : ℝ) h := by
    have he : ∀ᶠ u : ℝ in 𝓝[>] 0, u < h :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hh)
    filter_upwards [he, self_mem_nhdsWithin] with u hu hp
    exact ⟨hp, hu.le⟩
  have hreg : ∀ᵐ s : ℝ ∂volume, s ∈ K → IsUnit (A (s : ℂ)) := by
    have he := (finiteMatrix_commonSign_real_exception_countable hA hσ hh hcoer).measure_zero volume
    simpa only [ae_iff, not_imp, not_not] using he
  have hl : ∀ᵐ s : ℝ ∂volume.restrict K,
      Tendsto (fun u : ℝ => F u s) (𝓝[>] 0)
        (𝓝 ((finiteMatrixNegativeCount (A (s : ℂ)) : ℝ) * (σ * Real.pi))) := by
    filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK.measurableSet]
      with s hs hmem
    have ht := finiteMatrix_commonSign_traceLog_boundary (hA s hmem) (hreal s hmem)
      (hs hmem) hσ (tendsto_realUpperPath s)
      (hheight.mono fun u hu => hcoer u hu s hmem)
    exact ht.congr' (hheight.mono fun u hu => by simp only [F, ite_eq_left hu])
  have hm := aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) hF hl
  have hn : σ * Real.pi ≠ 0 :=
    mul_ne_zero (by intro hs; simp [hs] at hσ) Real.pi_ne_zero
  simpa only [mul_assoc, mul_inv_cancel₀ hn, mul_one] using hm.mul_const (σ * Real.pi)⁻¹

theorem integrable_density_finiteMatrixNegativeCount
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → H →L[ℂ] H} {ρ : α → ℝ} (hρ : Integrable ρ μ)
    (hc : AEStronglyMeasurable (fun s => (finiteMatrixNegativeCount (A s) : ℝ)) μ) :
    Integrable (fun s => ρ s * (finiteMatrixNegativeCount (A s) : ℝ)) μ := by
  apply (hρ.norm.mul_const (Module.finrank ℂ H : ℝ)).mono'
    (hρ.aestronglyMeasurable.mul hc)
  filter_upwards with s
  have hd : (finiteMatrixNegativeCount (A s) : ℝ) ≤ (Module.finrank ℂ H : ℝ) := by
    exact_mod_cast finiteMatrixNegativeCount_le_finrank (A s)
  change ‖ρ s * (finiteMatrixNegativeCount (A s) : ℝ)‖ ≤
    ‖ρ s‖ * (Module.finrank ℂ H : ℝ)
  simpa only [norm_mul, Real.norm_eq_abs, Nat.abs_cast] using
    mul_le_mul_of_nonneg_left hd (abs_nonneg (ρ s))

end HighDimensionalNeumannPolya
