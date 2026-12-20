module

public import HighDimensionalNeumannPolya.FiniteMatrixNuclearEmbedding
public import HighDimensionalNeumannPolya.LocalSignedQuantumLogBoundary
public import HighDimensionalNeumannPolya.NuclearTraceLogComparison

/-!
Actual finite matrix logarithms are holomorphic at signed coercive
parameters. Their boundary imaginary parts are sigma times pi times
the genuine strictly negative spectral count, for mixed real spectra.
All positive resolvents and eigenvalue directions follow from the
numerical-range inequality.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

def finiteMatrixNegativeCount (A : H →L[ℂ] H) : ℕ :=
  Module.finrank ℂ (positiveSpectralSubspace (-A))

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem finiteMatrix_signedCoercivity_oneSub_eigenvalue_im_neg (A : H →L[ℂ] H)
    {c : ℝ≥0} (hc : 0 < c) {σ : ℝ}
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im)
    {μ : ℂ} {v : H} (hv : v ≠ 0) (he : (1 - A) v = μ • v) :
    σ * μ.im < 0 := by
  have hself : (⟪v, v⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) v
  have hi : (⟪v, (1 - A) v⟫_ℂ).im = -(⟪v, A v⟫_ℂ).im := by
    simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_im,
      hself, zero_sub]
  have hm : (⟪v, (1 - A) v⟫_ℂ).im = μ.im * ‖v‖ ^ 2 := by
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (μ * (Complex.ofReal ‖v‖) ^ 2).im = μ.im * ‖v‖ ^ 2
    simp only [Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add]
  have hp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  have heq : (⟪v, A v⟫_ℂ).im = -μ.im * ‖v‖ ^ 2 := by linarith [hi, hm]
  have hh := hA v
  rw [heq] at hh
  have hcp : 0 < (c : ℝ) * ‖v‖ ^ 2 := mul_pos hc hp
  have heq' : σ * (-μ.im * ‖v‖ ^ 2) = -(σ * μ.im) * ‖v‖ ^ 2 := by ring
  rw [heq'] at hh
  nlinarith

theorem finiteMatrix_commonSign_traceLog_differentiable
    {A : ℂ → H →L[ℂ] H} {w : ℂ} (hA : DifferentiableAt ℂ A w)
    {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hcoer : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A w v⟫_ℂ).im) :
    DifferentiableAt ℂ (fun z => finiteMatrixTraceLog (A z)) w := by
  have hconst : DifferentiableAt ℂ (fun _ : ℂ => (1 : H →L[ℂ] H)) w :=
    differentiableAt_const _
  have hn : DifferentiableAt ℂ (fun z => finiteMatrixTraceOperator (1 - A z)) w := by
    exact (finiteMatrixTraceOperatorContinuous (H := H)).differentiableAt.comp w
      (hconst.sub hA)
  apply differentiableAt_nuclearTraceLog hn (by norm_num : (0 : ℝ) < 1)
  intro r hr
  simpa only [smul_zero, add_zero] using finiteMatrix_commonSign_positive_resolvents
    (A w) (0 : TraceOperator H H) (by simp) hc hσ hcoer 0 r hr

theorem finiteMatrix_commonSign_traceLog_boundary
    {A : ℂ → H →L[ℂ] H} {s σ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (A (t : ℂ)))
    (hreg : IsUnit (A (s : ℂ))) (hσ : |σ| = 1)
    {ι : Type*} {l : Filter ι} {γ : ι → ℂ} (hγ : Tendsto γ l (𝓝 (s : ℂ)))
    (hcoer : ∀ᶠ i in l, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A (γ i) v⟫_ℂ).im) :
    Tendsto (fun i => (finiteMatrixTraceLog (A (γ i))).im) l
      (𝓝 ((finiteMatrixNegativeCount (A (s : ℂ)) : ℝ) * (σ * Real.pi))) := by
  let B := fun z => finiteMatrixTraceOperator (1 - A z)
  have hBn : AnalyticAt ℂ B (s : ℂ) :=
    analyticAt_finiteMatrixTraceOperator (analyticAt_const.sub hA)
  have hBreal : ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (B (t : ℂ)).operator :=
    hreal.mono fun t ht => (IsSelfAdjoint.one _).sub ht
  have hBreg : (1 : ℂ) ∉ spectrum ℂ (B (s : ℂ)).operator := by
    rw [spectrum.mem_iff]
    simpa only [B, finiteMatrixTraceOperator, Algebra.algebraMap_eq_smul_one,
      one_smul, sub_sub_cancel, not_not] using hreg
  have hres := exists_localFiniteNuclearResolution hBn hBreal
    (by norm_num : (0 : ℝ) < 1) hBreg
  have hBself : IsSelfAdjoint (B (s : ℂ)).operator := hBreal.self_of_nhds
  have hU : ∀ᶠ i in l, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (B (γ i)).operator) := by
    filter_upwards [hcoer] with i hi
    obtain ⟨c, hc, hi⟩ := hi
    intro r hr
    simpa only [smul_zero, add_zero, B] using finiteMatrix_commonSign_positive_resolvents
      (A (γ i)) (0 : TraceOperator H H) (by simp) hc hσ hi 0 r hr
  have hsign : ∀ᶠ i in l, ∀ (μ : ℂ) (v : H), v ≠ 0 →
      (B (γ i)).operator v = μ • v → 0 < μ.re → σ * μ.im < 0 := by
    filter_upwards [hcoer] with i hi
    obtain ⟨c, hc, hi⟩ := hi
    intro μ v hv he _
    exact finiteMatrix_signedCoercivity_oneSub_eigenvalue_im_neg (A (γ i)) hc hi hv he
  have ht := tendsto_spectralLog_signed_im_of_localFiniteNuclearResolution
    hres hBself (by norm_num : (0 : ℝ) < 1) hσ hγ hU hsign
  have he : (B (s : ℂ)).operator - (1 : ℂ) • 1 = -A (s : ℂ) := by
    dsimp only [B, finiteMatrixTraceOperator]
    simp only [one_smul]
    abel
  simp only [Complex.ofReal_one] at ht
  have hd := congrArg (fun T : H →L[ℂ] H =>
    Module.finrank ℂ (positiveSpectralSubspace T)) he
  rw [hd] at ht
  simpa only [B, finiteMatrixTraceLog, finiteMatrixNegativeCount] using ht

end HighDimensionalNeumannPolya
