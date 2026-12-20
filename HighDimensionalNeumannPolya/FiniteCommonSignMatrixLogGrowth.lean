module

public import HighDimensionalNeumannPolya.FiniteCommonSignMatrixLogBoundary
public import HighDimensionalNeumannPolya.FiniteTraceLogDeterminant
public import HighDimensionalNeumannPolya.AnalyticDeterminantLogGrowth
public import HighDimensionalNeumannPolya.CompactTraceLogBounds

/-!
Finite matrix trace logarithms have uniformly bounded imaginary parts
and compact logarithmic growth under either coercive imaginary sign.
The growth follows from the actual analytic determinant and its
nonvanishing on the supplied strip, even at singular real parameters.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Module
open scoped Topology InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

theorem finiteMatrix_commonSign_traceLog_abs_im_le (A : H →L[ℂ] H)
    {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hcoer : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    |(finiteMatrixTraceLog A).im| ≤ (Module.finrank ℂ H : ℝ) * Real.pi := by
  apply TraceOperator.finite_trace_spectralLog_abs_im_le _
    (by norm_num : (0 : ℝ) < 1)
  intro r hr
  simpa only [smul_zero, add_zero] using finiteMatrix_commonSign_positive_resolvents
    A (0 : TraceOperator H H) (by simp) hc hσ hcoer 0 r hr

theorem finiteMatrix_commonSign_traceLog_norm_le_logDet
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ H)
    (A : H →L[ℂ] H) {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hcoer : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    ‖finiteMatrixTraceLog A‖ ≤ |Real.log ‖(finiteBasisMatrix b A).det‖| +
      (Module.finrank ℂ H : ℝ) * Real.pi := by
  have hu : ∀ r : ℝ, 0 < r → IsUnit
      (1 - (r⁻¹ : ℂ) • (finiteMatrixTraceOperator (1 - A)).operator) := by
    intro r hr
    simpa only [smul_zero, add_zero] using finiteMatrix_commonSign_positive_resolvents
      A (0 : TraceOperator H H) (by simp) hc hσ hcoer 0 r hr
  simpa only [finiteMatrixTraceLog, finiteMatrixTraceOperator, inv_one, Complex.ofReal_one,
    one_smul, sub_sub_cancel] using TraceOperator.finite_trace_spectralLog_norm_le
      b (finiteMatrixTraceOperator (1 - A)) (by norm_num : (0 : ℝ) < 1) hu

theorem finiteMatrix_commonSign_compact_traceLog_growth
    {A : ℂ → H →L[ℂ] H} {K : Set ℝ} (hK : IsCompact K)
    (hA : ∀ s ∈ K, AnalyticAt ℂ A (s : ℂ))
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h)
    (hcoer : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖finiteMatrixTraceLog (A ((s : ℂ) + Complex.I * u))‖ ≤
        C * (1 + |Real.log u|) := by
  let S : Set ℂ := {w | ∃ c : ℝ≥0, 0 < c ∧
    ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A w v⟫_ℂ).im}
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ h :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hh)).mono
      fun _ hu => hu.le
  have hlocal : ∀ s ∈ K, ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ᶠ w in 𝓝 (s : ℂ), w ∈ S → 0 < w.im →
        ‖finiteMatrixTraceLog (A w)‖ ≤ C * (1 + |Real.log w.im|) ∧
          |(finiteMatrixTraceLog (A w)).im| ≤ M := by
    intro s hs
    let b := Module.finBasis ℂ H
    let f := fun w => (finiteBasisMatrix b (A w)).det
    have hf : AnalyticAt ℂ f (s : ℂ) := analyticAt_finiteBasisMatrix_det b (hA s hs)
    have hfnz : ∀ᶠ u : ℝ in 𝓝[>] 0, f ((s : ℂ) + Complex.I * u) ≠ 0 := by
      filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
      obtain ⟨c, hc, he⟩ := hcoer u ⟨hup, hu⟩ s hs
      exact (finiteBasisMatrix_det_ne_zero_iff b _).mpr
        (signedImaginaryCoercivity_isUnit_inverse_norm_le _ hc hσ he).1
    obtain ⟨C, hC, hg⟩ := analytic_logNorm_upper_growth hf
      (not_eventually_zero_of_tendsto_nonzero (tendsto_realUpperPath s) hfnz)
    let M := (Module.finrank ℂ H : ℝ) * Real.pi + 1
    refine ⟨C + M, M, by dsimp only [M]; positivity, by dsimp only [M]; positivity, ?_⟩
    filter_upwards [hg] with w hw
    intro hS him
    obtain ⟨c, hc, he⟩ := hS
    have hn := finiteMatrix_commonSign_traceLog_norm_le_logDet b (A w) hc hσ he
    have hi := finiteMatrix_commonSign_traceLog_abs_im_le (A w) hc hσ he
    refine ⟨hn.trans ?_, hi.trans (le_add_of_nonneg_right zero_le_one)⟩
    have hm : 0 ≤ M := by dsimp only [M]; positivity
    have hg' := hw him
    dsimp only [f] at hg'
    dsimp only [M]
    nlinarith [abs_nonneg (Real.log w.im), mul_nonneg hm (abs_nonneg (Real.log w.im))]
  obtain ⟨C, _M, hC, _hM, hb⟩ := compact_upper_log_bounds hK hlocal
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hheight, self_mem_nhdsWithin]
    with u hu hle hup
  intro s hs
  exact (hu s hs (hcoer u ⟨hup, hle⟩ s hs) hup).1

end HighDimensionalNeumannPolya
