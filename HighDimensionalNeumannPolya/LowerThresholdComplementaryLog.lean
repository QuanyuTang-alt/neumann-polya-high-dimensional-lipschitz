module

public import HighDimensionalNeumannPolya.LocalComplementaryLog
public import HighDimensionalNeumannPolya.RegularLowerSpectralThreshold

/-!
The complementary nuclear logarithm at the original threshold is
bounded across a real point even when that threshold is an eigenvalue.
The projection uses a lower regular threshold. All assertions concern
the actual complementary nuclear family.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem lowerThreshold_complementaryNuclearFamily_log_segment
    {A : ℂ → TraceOperator H H} {P : ℂ → H →L[ℂ] H} {s ρ Λ : ℝ}
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (ρ : ℂ) • 1)).starProjection) :
    ∀ q ∈ Icc (0 : ℝ) 1, IsUnit (1 - (q : ℂ) •
      ((Λ⁻¹ : ℂ) • (complementaryNuclearFamily A P (s : ℂ)).operator)) := by
  rw [complementaryNuclearFamily_eq_upperSpectralComplement A P s ρ hbase]
  exact lowerThresholdComplement_log_segment _ hself hρ hρΛ hreg

theorem lowerThreshold_differentiableAt_complementarySpectralLog
    {A : ℂ → TraceOperator H H} {P : ℂ → H →L[ℂ] H} {s ρ Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hP : AnalyticAt ℂ P (s : ℂ))
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (ρ : ℂ) • 1)).starProjection) :
    DifferentiableAt ℂ (fun w =>
      TraceOperator.spectralLog (complementaryNuclearFamily A P w) Λ) (s : ℂ) :=
  (TraceOperator.differentiableAt_spectralLog _ Λ
    (lowerThreshold_complementaryNuclearFamily_log_segment hself hρ hρΛ hreg hbase)).comp _
      (analyticAt_complementaryNuclearFamily hA hP).differentiableAt

theorem lowerThreshold_eventually_complementaryNuclearFamily_log_segment
    {A : ℂ → TraceOperator H H} {P : ℂ → H →L[ℂ] H} {s ρ Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hP : AnalyticAt ℂ P (s : ℂ))
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (ρ : ℂ) • 1)).starProjection) :
    ∀ᶠ w in 𝓝 (s : ℂ), ∀ q ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) •
        (complementaryNuclearFamily A P w).operator)) := by
  obtain ⟨u, hu, hmem, hall⟩ :=
    TraceOperator.logOneSub_segment_neighborhood
      ((Λ⁻¹ : ℂ) • complementaryNuclearFamily A P (s : ℂ))
      (lowerThreshold_complementaryNuclearFamily_log_segment hself hρ hρΛ hreg hbase)
  have hc : ContinuousAt (fun w => (Λ⁻¹ : ℂ) • complementaryNuclearFamily A P w) (s : ℂ) :=
    (analyticAt_complementaryNuclearFamily hA hP).continuousAt.const_smul (Λ⁻¹ : ℂ)
  filter_upwards [hc.preimage_mem_nhds (hu.mem_nhds hmem)] with w hw
  exact hall _ hw

theorem lowerThreshold_complementarySpectralLog_trace_im_eq_zero
    {A : ℂ → TraceOperator H H} {P : ℂ → H →L[ℂ] H} {s ρ Λ : ℝ}
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (ρ : ℂ) • 1)).starProjection) :
    (operatorTrace (TraceOperator.spectralLog
      (complementaryNuclearFamily A P (s : ℂ)) Λ).operator).im = 0 := by
  apply TraceOperator.spectralLog_trace_im_eq_zero _ _ Λ
    (lowerThreshold_complementaryNuclearFamily_log_segment hself hρ hρΛ hreg hbase)
  rw [complementaryNuclearFamily_eq_upperSpectralComplement A P s ρ hbase]
  exact upperSpectralComplement_selfAdjoint _ hself ρ

theorem lowerThreshold_complementarySpectralLog_locally_bounded
    {A : ℂ → TraceOperator H H} {P : ℂ → H →L[ℂ] H} {s ρ Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hP : AnalyticAt ℂ P (s : ℂ))
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (ρ : ℂ) • 1)).starProjection) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ w in 𝓝 (s : ℂ),
      ‖TraceOperator.spectralLog (complementaryNuclearFamily A P w) Λ‖ ≤ M := by
  have hlog := lowerThreshold_differentiableAt_complementarySpectralLog
    hA hP hself hρ hρΛ hreg hbase
  refine ⟨‖TraceOperator.spectralLog (complementaryNuclearFamily A P (s : ℂ)) Λ‖ + 1,
    by positivity, ?_⟩
  exact (hlog.continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ hw => hw.le

theorem lowerThreshold_complementarySpectralLog_trace_im_tendsto
    {A : ℂ → TraceOperator H H} {P : ℂ → H →L[ℂ] H} {s ρ Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hP : AnalyticAt ℂ P (s : ℂ))
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (ρ : ℂ) • 1)).starProjection) :
    Tendsto (fun w => (operatorTrace (TraceOperator.spectralLog
      (complementaryNuclearFamily A P w) Λ).operator).im) (𝓝 (s : ℂ)) (𝓝 0) := by
  have hlog := lowerThreshold_differentiableAt_complementarySpectralLog
    hA hP hself hρ hρΛ hreg hbase
  have hzero := lowerThreshold_complementarySpectralLog_trace_im_eq_zero
    hself hρ hρΛ hreg hbase
  have ht := (TraceOperator.imaginaryTrace (H := H)).continuous.continuousAt.comp
    hlog.continuousAt
  simpa only [Function.comp_def, TraceOperator.imaginaryTrace_apply, hzero] using ht.tendsto

end HighDimensionalNeumannPolya
