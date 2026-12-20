module

public import HighDimensionalNeumannPolya.AnalyticDeterminantLogGrowth
public import HighDimensionalNeumannPolya.FiniteSpectralScaling

/-!
The actual transported finite nuclear block has a determinant with
logarithmic upper-half-plane growth. Original positive resolvent units
exclude local identically zero determinants, including at a threshold
equality. The spectral projection threshold and logarithm threshold
are kept separate.
-/

@[expose] public noncomputable section

open Module Filter Set
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem fixedFiniteBlockDeterminant_logNorm_upper_growth
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H) (s : ℝ)
    [FiniteDimensional ℂ (P (s : ℂ)).range]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℂ (P (s : ℂ)).range)
    (hB : AnalyticAt ℂ (fixedNuclearBlock A P (s : ℂ)) (s : ℂ))
    (hP₀ : P (s : ℂ) * P (s : ℂ) = P (s : ℂ))
    (hprop : ∀ᶠ w in 𝓝 (s : ℂ), P w * P w = P w ∧
      (A w).operator * P w = P w * (A w).operator)
    (hU : ∀ᶠ w in 𝓝 (s : ℂ), IsUnit (projectionTransport (P (s : ℂ)) (P w)))
    {Λ : ℝ} (hΛ : 0 < Λ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {γ : ι → ℂ}
    (hγ : Tendsto γ l (𝓝 (s : ℂ)))
    (hunits : ∀ᶠ i in l, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (A (γ i)).operator)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 (s : ℂ), 0 < w.im →
      |Real.log ‖fixedFiniteBlockDeterminant A P (s : ℂ) b Λ w‖| ≤
        C * (1 + |Real.log w.im|) := by
  have hop := (TraceOperator.inclusion (H := (P (s : ℂ)).range)
    (K := (P (s : ℂ)).range)).analyticAt _
      |>.comp (f := fixedNuclearBlock A P (s : ℂ)) hB
  have hdet : AnalyticAt ℂ (fixedFiniteBlockDeterminant A P (s : ℂ) b Λ) (s : ℂ) :=
    analyticAt_finiteBasisMatrix_det b
      (analyticAt_const.sub (hop.const_smul (c := (Λ⁻¹ : ℂ))))
  have hn : ∀ᶠ i in l, fixedFiniteBlockDeterminant A P (s : ℂ) b Λ (γ i) ≠ 0 := by
    filter_upwards [hγ.eventually hprop, hγ.eventually hU, hunits] with i hp hu ha
    apply (fixedFiniteBlockDeterminant_ne_zero_iff A P (s : ℂ) b Λ (γ i)).mpr
    exact fixedNuclearBlock_positive_resolvents A P (s : ℂ) (γ i)
      hP₀ hp.1 hp.2 hu ha Λ hΛ
  exact analytic_logNorm_upper_growth hdet
    (not_eventually_zero_of_tendsto_nonzero hγ hn)

def HasLocalFiniteDeterminantGrowth (A : ℂ → TraceOperator H H) (s ρ Λ : ℝ) : Prop :=
  ∃ (P : ℂ → H →L[ℂ] H) (hfin : FiniteDimensional ℂ (P (s : ℂ)).range),
    AnalyticAt ℂ P (s : ℂ) ∧
    P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (ρ : ℂ) • 1)).starProjection ∧
    (∀ᶠ w in 𝓝 (s : ℂ), P w * P w = P w ∧
      (A w).operator * P w = P w * (A w).operator ∧
      FiniteDimensional ℂ (P w).range ∧ Module.finrank ℂ (P w).range =
        Module.finrank ℂ (positiveSpectralSubspace ((A (s : ℂ)).operator -
          (ρ : ℂ) • 1))) ∧
    (letI := hfin; AnalyticAt ℂ (fixedNuclearBlock A P (s : ℂ)) (s : ℂ)) ∧
    (∀ᶠ w in 𝓝 (s : ℂ), IsUnit (projectionTransport (P (s : ℂ)) (P w))) ∧
    (letI := hfin; ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 (s : ℂ), 0 < w.im →
      |Real.log ‖fixedFiniteBlockDeterminant A P (s : ℂ)
        (Module.finBasis ℂ (P (s : ℂ)).range) Λ w‖| ≤
          C * (1 + |Real.log w.im|))

theorem localFiniteNuclearResolution_determinant_growth
    {A : ℂ → TraceOperator H H} {s ρ Λ : ℝ}
    (hres : HasLocalFiniteNuclearResolution A s ρ) (hΛ : 0 < Λ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {γ : ι → ℂ}
    (hγ : Tendsto γ l (𝓝 (s : ℂ)))
    (hunits : ∀ᶠ i in l, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (A (γ i)).operator)) :
    HasLocalFiniteDeterminantGrowth A s ρ Λ := by
  obtain ⟨P, hfin, hP, hbase, hprop, hB, hU, _hseg, _hbound, _hlimit⟩ := hres
  let := hfin
  refine ⟨P, hfin, hP, hbase, hprop, hB, hU, ?_⟩
  exact fixedFiniteBlockDeterminant_logNorm_upper_growth A P s
    (Module.finBasis ℂ (P (s : ℂ)).range) hB hprop.self_of_nhds.1
    (hprop.mono fun _ hp => ⟨hp.1, hp.2.1⟩) hU hΛ hγ hunits

end HighDimensionalNeumannPolya
