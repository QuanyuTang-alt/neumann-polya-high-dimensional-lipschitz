module

public import HighDimensionalNeumannPolya.RealCircleProjection
public import HighDimensionalNeumannPolya.AnalyticRealIdentity
public import HighDimensionalNeumannPolya.IdempotentRankStability

/-!
An analytic operator family that is trace class and self-adjoint at
nearby real parameters has a genuine analytic finite spectral
projection near every regular positive real threshold. Its rank
is locally constant in the complex parameter and equals the actual
upper spectral dimension at the base point.
-/

@[expose] public noncomputable section

open Set Metric Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_localFiniteSpectralProjection {A : ℂ → H →L[ℂ] H} {s : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in 𝓝 s, IsTraceClass (A (t : ℂ)) ∧ IsSelfAdjoint (A (t : ℂ)))
    {Λ : ℝ} (hΛ : 0 < Λ) (hreg : (Λ : ℂ) ∉ spectrum ℂ (A (s : ℂ))) :
    ∃ P : ℂ → H →L[ℂ] H, AnalyticAt ℂ P (s : ℂ) ∧
      P (s : ℂ) = (positiveSpectralSubspace (A (s : ℂ) - (Λ : ℂ) • 1)).starProjection ∧
      ∀ᶠ w in 𝓝 (s : ℂ),
        P w * P w = P w ∧ A w * P w = P w * A w ∧
        FiniteDimensional ℂ (P w).range ∧
        Module.finrank ℂ (P w).range =
          Module.finrank ℂ (positiveSpectralSubspace (A (s : ℂ) - (Λ : ℂ) • 1)) := by
  have hbase : IsTraceClass (A (s : ℂ)) ∧ IsSelfAdjoint (A (s : ℂ)) :=
    hreal.self_of_nhds
  obtain ⟨c, R, hR, _hzero, hu₀, hinside⟩ :=
    exists_realThresholdSpectralCircle (A (s : ℂ)) hbase.2 hΛ hreg
  let P : ℂ → H →L[ℂ] H := fun w => rieszCircleOperator c hR.le (A w)
  have hP : AnalyticAt ℂ P (s : ℂ) :=
    analyticAt_rieszCircleOperator hA c hR.le hu₀
  have hP₀ : P (s : ℂ) =
      (positiveSpectralSubspace (A (s : ℂ) - (Λ : ℂ) • 1)).starProjection :=
    rieszCircleOperator_eq_upperProjection c hR.le (A (s : ℂ))
      hbase.1.isCompactOperator hbase.2 Λ hu₀ hinside
  have hu := eventually_circle_resolvent hA c R hu₀
  have hur : ∀ᶠ t : ℝ in 𝓝 s,
      ∀ z ∈ sphere c R, z ∈ resolventSet ℂ (A (t : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually hu
  have hidr : ∀ᶠ t : ℝ in 𝓝 s, P (t : ℂ) * P (t : ℂ) = P (t : ℂ) := by
    filter_upwards [hreal, hur] with t ht hut
    exact rieszCircleOperator_idempotent c hR.le _ ht.1.isCompactOperator ht.2 hut
  have hcommr : ∀ᶠ t : ℝ in 𝓝 s,
      A (t : ℂ) * P (t : ℂ) = P (t : ℂ) * A (t : ℂ) := by
    filter_upwards [hreal, hur] with t ht hut
    exact rieszCircleOperator_commutes c hR.le _ ht.1.isCompactOperator ht.2 hut
  have hid := analyticAt_eventually_idempotent_of_real hP hidr
  have hcomm : ∀ᶠ w in 𝓝 (s : ℂ), A w * P w = P w * A w := by
    have hz := analyticAt_eventually_zero_of_real
      ((hA.mul hP).sub (hP.mul hA)) (hcommr.mono fun _ ht => sub_eq_zero.mpr ht)
    exact hz.mono fun _ ht => sub_eq_zero.mp ht
  let S := positiveSpectralSubspace (A (s : ℂ) - (Λ : ℂ) • 1)
  let : FiniteDimensional ℂ S := hbase.1.finiteDimensional_positiveSpectralSubspace hbase.2 hΛ
  have hrange : (P (s : ℂ)).range = S := by
    rw [hP₀, Submodule.range_starProjection]
  let : FiniteDimensional ℂ (P (s : ℂ)).range := hrange.symm ▸ inferInstance
  have hnorm : ∀ᶠ w in 𝓝 (s : ℂ), ‖P w - P (s : ℂ)‖ < 1 := by
    have hn := hP.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (P (s : ℂ)) zero_lt_one)
    filter_upwards [hn] with w hw
    simpa only [mem_preimage, mem_ball, dist_eq_norm] using hw
  refine ⟨P, hP, hP₀, ?_⟩
  filter_upwards [hid, hcomm, hnorm] with w hi hc hn
  have hfin := idempotent_finiteRange_stability (P (s : ℂ)) (P w)
    hid.self_of_nhds hi hn
  refine ⟨hi, hc, hfin.1, ?_⟩
  calc
    _ = Module.finrank ℂ (P (s : ℂ)).range := hfin.2
    _ = Module.finrank ℂ S := by rw [hrange]

end HighDimensionalNeumannPolya
