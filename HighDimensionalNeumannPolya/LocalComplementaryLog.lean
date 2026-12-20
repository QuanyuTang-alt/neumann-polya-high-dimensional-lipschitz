module

public import HighDimensionalNeumannPolya.LocalFiniteSpectralProjection
public import HighDimensionalNeumannPolya.RealNuclearAnalyticFamily
public import HighDimensionalNeumannPolya.ComplementarySpectralGap
public import HighDimensionalNeumannPolya.TraceLogReality

/-!
The analytic finite spectral projection gives a complementary
nuclear family whose logarithm is differentiable and continuous
across a regular real parameter. Its nuclear norm is locally bounded,
all logarithm segments remain units, and its imaginary trace tends
to zero.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def complementaryNuclearFamily (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (w : ℂ) : TraceOperator H H :=
  TraceOperator.compLeft (1 - P w) (A w)

@[simp] theorem complementaryNuclearFamily_operator
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H) (w : ℂ) :
    (complementaryNuclearFamily A P w).operator = (1 - P w) * (A w).operator := rfl

theorem analyticAt_complementaryNuclearFamily {A : ℂ → TraceOperator H H}
    {P : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hP : AnalyticAt ℂ P z) :
    AnalyticAt ℂ (complementaryNuclearFamily A P) z :=
  TraceOperator.analyticAt_compLeft ((analyticAt_const (v := 1)).sub hP) hA

theorem complementaryNuclearFamily_eq_upperSpectralComplement
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H) (s Λ : ℝ)
    (hP : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (Λ : ℂ) • 1)).starProjection) :
    complementaryNuclearFamily A P (s : ℂ) = upperSpectralComplement (A (s : ℂ)) Λ := by
  apply TraceOperator.ext
  simp only [complementaryNuclearFamily_operator, upperSpectralComplement_operator, hP]

theorem complementaryNuclearFamily_log_segment {A : ℂ → TraceOperator H H}
    {P : ℂ → H →L[ℂ] H} {s Λ : ℝ}
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (Λ : ℂ) • 1)).starProjection) :
    ∀ q ∈ Icc (0 : ℝ) 1, IsUnit (1 - (q : ℂ) •
      ((Λ⁻¹ : ℂ) • (complementaryNuclearFamily A P (s : ℂ)).operator)) := by
  rw [complementaryNuclearFamily_eq_upperSpectralComplement A P s Λ hbase]
  exact upperSpectralComplement_log_segment _ hself hΛ hreg

theorem differentiableAt_complementarySpectralLog {A : ℂ → TraceOperator H H}
    {P : ℂ → H →L[ℂ] H} {s Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hP : AnalyticAt ℂ P (s : ℂ))
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (Λ : ℂ) • 1)).starProjection) :
    DifferentiableAt ℂ (fun w =>
      TraceOperator.spectralLog (complementaryNuclearFamily A P w) Λ) (s : ℂ) :=
  (TraceOperator.differentiableAt_spectralLog _ Λ
    (complementaryNuclearFamily_log_segment hself hΛ hreg hbase)).comp _
      (analyticAt_complementaryNuclearFamily hA hP).differentiableAt

theorem eventually_complementaryNuclearFamily_log_segment {A : ℂ → TraceOperator H H}
    {P : ℂ → H →L[ℂ] H} {s Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hP : AnalyticAt ℂ P (s : ℂ))
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (Λ : ℂ) • 1)).starProjection) :
    ∀ᶠ w in 𝓝 (s : ℂ), ∀ q ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) •
        (complementaryNuclearFamily A P w).operator)) := by
  obtain ⟨u, hu, hmem, hall⟩ :=
    TraceOperator.logOneSub_segment_neighborhood
      ((Λ⁻¹ : ℂ) • complementaryNuclearFamily A P (s : ℂ))
      (complementaryNuclearFamily_log_segment hself hΛ hreg hbase)
  have hc : ContinuousAt (fun w => (Λ⁻¹ : ℂ) • complementaryNuclearFamily A P w) (s : ℂ) :=
    (analyticAt_complementaryNuclearFamily hA hP).continuousAt.const_smul (Λ⁻¹ : ℂ)
  have hn := hc.preimage_mem_nhds (hu.mem_nhds hmem)
  filter_upwards [hn] with w hw
  exact hall _ hw

theorem complementarySpectralLog_trace_im_eq_zero {A : ℂ → TraceOperator H H}
    {P : ℂ → H →L[ℂ] H} {s Λ : ℝ}
    (hself : IsSelfAdjoint (A (s : ℂ)).operator) (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hbase : P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (Λ : ℂ) • 1)).starProjection) :
    (operatorTrace (TraceOperator.spectralLog
      (complementaryNuclearFamily A P (s : ℂ)) Λ).operator).im = 0 := by
  apply TraceOperator.spectralLog_trace_im_eq_zero _ _ Λ
    (complementaryNuclearFamily_log_segment hself hΛ hreg hbase)
  rw [complementaryNuclearFamily_eq_upperSpectralComplement A P s Λ hbase]
  exact upperSpectralComplement_selfAdjoint _ hself Λ

def HasLocalFiniteProjectionComplementaryLog (A : ℂ → TraceOperator H H) (s Λ : ℝ) : Prop :=
    ∃ P : ℂ → H →L[ℂ] H, AnalyticAt ℂ P (s : ℂ) ∧
      P (s : ℂ) =
        (positiveSpectralSubspace ((A (s : ℂ)).operator - (Λ : ℂ) • 1)).starProjection ∧
      (∀ᶠ w in 𝓝 (s : ℂ), P w * P w = P w ∧
        (A w).operator * P w = P w * (A w).operator ∧
        FiniteDimensional ℂ (P w).range ∧ Module.finrank ℂ (P w).range =
          Module.finrank ℂ (positiveSpectralSubspace ((A (s : ℂ)).operator -
            (Λ : ℂ) • 1))) ∧
      DifferentiableAt ℂ (fun w =>
        TraceOperator.spectralLog (complementaryNuclearFamily A P w) Λ) (s : ℂ) ∧
      (∀ᶠ w in 𝓝 (s : ℂ), ∀ q ∈ Icc (0 : ℝ) 1,
        IsUnit (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) •
          (complementaryNuclearFamily A P w).operator))) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ᶠ w in 𝓝 (s : ℂ),
        ‖TraceOperator.spectralLog (complementaryNuclearFamily A P w) Λ‖ ≤ M) ∧
      Tendsto (fun w => (operatorTrace (TraceOperator.spectralLog
        (complementaryNuclearFamily A P w) Λ).operator).im) (𝓝 (s : ℂ)) (𝓝 0)

theorem exists_localFiniteProjection_complementaryLog {A : ℂ → TraceOperator H H} {s : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (A (t : ℂ)).operator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hreg : (Λ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator) :
    HasLocalFiniteProjectionComplementaryLog A s Λ := by
  have hop : AnalyticAt ℂ (fun w => (A w).operator) (s : ℂ) :=
    (TraceOperator.inclusion (H := H) (K := H)).analyticAt _
      |>.comp (f := A) hA
  obtain ⟨P, hP, hbase, hproperties⟩ := exists_localFiniteSpectralProjection hop
    (hreal.mono fun t ht => ⟨(A (t : ℂ)).traceClass, ht⟩) hΛ hreg
  have hself := hreal.self_of_nhds
  have hlog := differentiableAt_complementarySpectralLog hA hP hself hΛ hreg hbase
  have hzero := complementarySpectralLog_trace_im_eq_zero hself hΛ hreg hbase
  refine ⟨P, hP, hbase, hproperties, hlog,
    eventually_complementaryNuclearFamily_log_segment hA hP hself hΛ hreg hbase, ?_, ?_⟩
  · refine ⟨‖TraceOperator.spectralLog (complementaryNuclearFamily A P (s : ℂ)) Λ‖ + 1,
      by positivity, ?_⟩
    exact (hlog.continuousAt.norm.tendsto.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ hw => hw.le
  · have ht := (TraceOperator.imaginaryTrace (H := H)).continuous.continuousAt.comp
      hlog.continuousAt
    simpa only [Function.comp_def, TraceOperator.imaginaryTrace_apply, hzero] using ht.tendsto

end HighDimensionalNeumannPolya
