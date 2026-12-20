module

public import HighDimensionalNeumannPolya.FiniteSpectralScaling

/-!
The actual local finite nuclear resolution identifies the imaginary
trace-log boundary with the dimension of the genuine upper spectral
subspace. All finite Jordan parts and the actual complementary
nuclear logarithm are included.
-/

@[expose] public noncomputable section

open Module Module.End Set Filter
open scoped Topology Classical

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem tendsto_spectralLog_im_of_localFiniteNuclearResolution
    {A : ℂ → TraceOperator H H} {s Λ : ℝ}
    (hres : HasLocalFiniteNuclearResolution A s Λ)
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hΛ : 0 < Λ)
    {ι : Type*} {l : Filter ι} {γ : ι → ℂ} (hγ : Tendsto γ l (𝓝 (s : ℂ)))
    (hunits : ∀ᶠ i in l, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (A (γ i)).operator))
    (hsign : ∀ᶠ i in l, ∀ (μ : ℂ) (u : H), u ≠ 0 →
      (A (γ i)).operator u = μ • u → 0 < μ.re → μ.im < 0) :
    Tendsto (fun i => (operatorTrace (TraceOperator.spectralLog (A (γ i)) Λ).operator).im)
      l (𝓝 ((finrank ℂ (positiveSpectralSubspace
        ((A (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) := by
  obtain ⟨P, hfin, _hP, hbase, hprop, hB, hU, hCseg, _hCbound, hClimit⟩ := hres
  let := hfin
  have hp₀ := hprop.self_of_nhds
  have hP₀ := hp₀.1
  let B : ℂ → TraceOperator (P (s : ℂ)).range (P (s : ℂ)).range :=
    fun w => (Λ⁻¹ : ℂ) • fixedNuclearBlock A P (s : ℂ) w
  have hBcont : ContinuousAt B (s : ℂ) :=
    (hB.const_smul (c := (Λ⁻¹ : ℂ))).continuousAt
  have hBop : Tendsto (fun i => (B (γ i)).operator) l (𝓝 (B (s : ℂ)).operator) :=
    (TraceOperator.inclusion.continuous.continuousAt.comp hBcont).tendsto.comp hγ
  have hBspectrum : ∀ μ ∈ spectrum ℂ (B (s : ℂ)).operator, 1 < μ.re ∧ μ.im = 0 := by
    simp only [B, TraceOperator.operator_smul, fixedNuclearBlock_base A P (s : ℂ) hP₀,
      TraceOperator.compression_operator]
    exact scaled_finite_spectrum_upper _ hΛ
      (fixedProjectionCompression_upper_spectrum (A (s : ℂ)).operator (P (s : ℂ))
        hself Λ hP₀ hp₀.2.1 hbase)
  have hBunits : ∀ᶠ i in l, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (B (γ i)).operator) := by
    filter_upwards [hγ.eventually hprop, hγ.eventually hU, hunits] with i hp hu ha
    have hh := fixedNuclearBlock_positive_resolvents A P (s : ℂ) (γ i)
      hP₀ hp.1 hp.2.1 hu ha
    simpa only [B, TraceOperator.operator_smul, Complex.ofReal_inv] using
      positive_resolvents_real_smul _ hh (inv_pos.mpr hΛ)
  have hBsign : ∀ᶠ i in l, ∀ μ : Module.End.Eigenvalues (B (γ i)).operator.toLinearMap,
      μ.val.im ≤ 0 := by
    filter_upwards [eventually_spectrum_principalLogPiNeighborhood hBop hBspectrum
      (by norm_num : (0 : ℝ) < 1), hγ.eventually hprop, hγ.eventually hU, hsign]
      with i hb hp hu hi
    intro μ
    have hm : μ.val ∈ spectrum ℂ (B (γ i)).operator := by
      rw [ContinuousLinearMap.spectrum_eq]
      exact Module.End.HasEigenvalue.mem_spectrum μ.property
    have hre : 0 < μ.val.re := lt_trans (by norm_num) (hb hm).1
    have hi' (ν : ℂ) (v : (P (s : ℂ)).range) (hv : v ≠ 0)
        (he : (fixedNuclearBlock A P (s : ℂ) (γ i)).operator v = ν • v)
        (hν : 0 < ν.re) : ν.im < 0 := by
      obtain ⟨u, hn, he⟩ := fixedNuclearBlock_lift_eigenvector A P (s : ℂ) (γ i)
        hP₀ hp.1 hp.2.1 hu hv he
      exact hi ν u hn he hν
    exact (scaled_finite_eigenvalue_im_neg _ hΛ hi' μ hre).le
  have hBlimit := tendsto_finite_trace_logOneSub_im hBop hBspectrum hBunits hBsign
  have hsplit : ∀ᶠ i in l,
      (operatorTrace (TraceOperator.spectralLog (A (γ i)) Λ).operator).im =
        (operatorTrace (TraceOperator.logOneSub (B (γ i))).operator).im +
        (operatorTrace (TraceOperator.spectralLog
          (complementaryNuclearFamily A P (γ i)) Λ).operator).im := by
    filter_upwards [hγ.eventually hprop, hγ.eventually hU, hγ.eventually hCseg, hunits]
      with i hp hu hc ha
    have hs : ∀ q ∈ Icc (0 : ℝ) 1,
        IsUnit (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) • (A (γ i)).operator)) := by
      intro q hq
      simpa only [Complex.ofReal_inv] using
        resolvent_segment_isUnit_of_positive_resolvents _
          (positive_resolvents_real_smul _ ha (inv_pos.mpr hΛ)) hq.1
    have hh := congrArg Complex.im
      (fixedNuclearBlock_trace_split A P (s : ℂ) (γ i) hP₀ hp.1 hp.2.1 hu Λ hs hc)
    simpa only [TraceOperator.spectralLog, B, Complex.add_im] using hh
  have heq : (fun i =>
      (operatorTrace (TraceOperator.logOneSub (B (γ i))).operator).im +
        (operatorTrace (TraceOperator.spectralLog
          (complementaryNuclearFamily A P (γ i)) Λ).operator).im) =ᶠ[l]
      (fun i => (operatorTrace (TraceOperator.spectralLog (A (γ i)) Λ).operator).im) := by
    filter_upwards [hsplit] with i hi
    exact hi.symm
  have hh := (hBlimit.add (hClimit.comp hγ)).congr' heq
  simpa only [add_zero, hp₀.2.2.2] using hh

end HighDimensionalNeumannPolya
