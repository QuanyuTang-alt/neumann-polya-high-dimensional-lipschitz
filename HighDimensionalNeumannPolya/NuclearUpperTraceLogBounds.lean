module

public import HighDimensionalNeumannPolya.OriginalQuantumTraceLogGrowth

/-!
A nuclear analytic family that is self-adjoint on the real axis and
has all positive resolvents on an upper strip has locally bounded
imaginary trace and at most logarithmic full trace growth. The target
threshold may itself belong to the base spectrum.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem localUpperTraceLogBounds_of_nuclear_analyticAt
    {A : ℂ → TraceOperator H H} {S : Set ℂ} {s Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ))
    (hself : ∀ᶠ v : ℝ in 𝓝 s, IsSelfAdjoint (A (v : ℂ)).operator)
    (hΛ : 0 < Λ)
    (hpath : ∀ᶠ u : ℝ in 𝓝[>] 0, (s : ℂ) + Complex.I * u ∈ S)
    (hunit : ∀ w ∈ S, 0 < w.im → ∀ R : ℝ, 0 < R →
      IsUnit (1 - (R⁻¹ : ℂ) • (A w).operator)) :
    HasLocalUpperTraceLogBounds A S s Λ := by
  have hself₀ := hself.self_of_nhds
  obtain ⟨ρ, hhalf, hρΛ, hreg, _hselect⟩ :=
    exists_regularLowerSpectralThreshold (A (s : ℂ)) hself₀ (half_pos hΛ) (half_lt_self hΛ)
  have hρ : 0 < ρ := (half_pos hΛ).trans hhalf
  have hres := exists_localFiniteNuclearResolution hA hself hρ hreg
  have hgrowth : HasLocalFiniteDeterminantGrowth A s ρ Λ := by
    apply localFiniteNuclearResolution_determinant_growth hres hΛ (tendsto_realUpperPath s)
    filter_upwards [hpath, self_mem_nhdsWithin] with u hp hu
    intro R hR
    apply hunit _ hp
    · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, mem_Ioi] using hu
    · exact hR
  obtain ⟨C, M, hC, hM, hb⟩ :=
    localFiniteDeterminantGrowth_trace_bounds hA hself₀ hρ hρΛ.le hreg hgrowth
  refine ⟨C, M, hC, hM, ?_⟩
  filter_upwards [hb] with w hw
  exact fun hs him => hw him (hunit w hs him)

end HighDimensionalNeumannPolya
