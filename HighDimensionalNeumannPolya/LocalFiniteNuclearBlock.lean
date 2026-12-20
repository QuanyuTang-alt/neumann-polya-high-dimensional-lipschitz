module

public import HighDimensionalNeumannPolya.SimilarityTraceLog

/-!
The actual local spectral projection yields an analytic nuclear block
on its fixed base range. Its logarithmic trace equals the moving
projection corner of the original family, and the full logarithmic
trace splits into this finite block and the complementary logarithm.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceOperator

theorem analyticAt_conjugation {A : ℂ → TraceOperator H H}
    {U : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hU : AnalyticAt ℂ U z) (hu : IsUnit (U z)) :
    AnalyticAt ℂ (fun w => conjugation (U w) (A w)) z := by
  have hi : AnalyticAt ℂ Ring.inverse (U z) :=
    analyticAt_inverse (𝕜 := ℂ) hu.unit
  have hV := hi.comp (f := U) hU
  exact analyticAt_compRight hU (analyticAt_compLeft hV hA)

end TraceOperator

def fixedNuclearBlock (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (z : ℂ) [FiniteDimensional ℂ (P z).range] (w : ℂ) : TraceOperator (P z).range (P z).range :=
  TraceOperator.compression (P z)
    (TraceOperator.conjugation (projectionTransport (P z) (P w)) (A w))

@[simp] theorem fixedNuclearBlock_operator (A : ℂ → TraceOperator H H)
    (P : ℂ → H →L[ℂ] H) (z : ℂ) [FiniteDimensional ℂ (P z).range] (w : ℂ) :
    (fixedNuclearBlock A P z w).operator =
      fixedProjectionCompression (P z) (transportedOperator (P z) (P w) (A w).operator) := rfl

theorem fixedNuclearBlock_base (A : ℂ → TraceOperator H H)
    (P : ℂ → H →L[ℂ] H) (z : ℂ) [FiniteDimensional ℂ (P z).range]
    (hP : P z * P z = P z) :
    fixedNuclearBlock A P z z = TraceOperator.compression (P z) (A z) := by
  apply TraceOperator.ext
  rw [fixedNuclearBlock_operator, transportedOperator_self _ _ hP,
    TraceOperator.compression_operator]

theorem analyticAt_fixedNuclearBlock {A : ℂ → TraceOperator H H}
    {P : ℂ → H →L[ℂ] H} {z : ℂ} [FiniteDimensional ℂ (P z).range]
    (hA : AnalyticAt ℂ A z) (hP : AnalyticAt ℂ P z) (hP₀ : P z * P z = P z) :
    AnalyticAt ℂ (fixedNuclearBlock A P z) z := by
  have hU := analyticAt_projectionTransport hP (P z)
  have hu : IsUnit (projectionTransport (P z) (P z)) := by
    rw [projectionTransport_self _ hP₀]
    exact isUnit_one
  have hB := TraceOperator.analyticAt_conjugation hA hU hu
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ)
    (TraceOperator.compression (P z)) _).comp
      (f := fun w => TraceOperator.conjugation (projectionTransport (P z) (P w)) (A w)) hB

theorem fixedNuclearBlock_log_segment
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (z w : ℂ) [FiniteDimensional ℂ (P z).range]
    (hP : P z * P z = P z) (hQ : P w * P w = P w)
    (hc : (A w).operator * P w = P w * (A w).operator)
    (hu : IsUnit (projectionTransport (P z) (P w))) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (A w).operator))) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) •
      ((Λ⁻¹ : ℂ) • (fixedNuclearBlock A P z w).operator)) := by
  let U := projectionTransport (P z) (P w)
  have hcomm : (TraceOperator.conjugation U (A w)).operator * P z =
      P z * (TraceOperator.conjugation U (A w)).operator :=
    projectionTransport_conjugate_commutes (P z) (P w) (A w).operator hP hQ hc hu
  have hscaledcomm : (((Λ⁻¹ : ℂ) • TraceOperator.conjugation U (A w)).operator) * P z =
      P z * (((Λ⁻¹ : ℂ) • TraceOperator.conjugation U (A w)).operator) := by
    rw [TraceOperator.operator_smul, smul_mul_assoc, hcomm, mul_smul_comm]
  have hseg := TraceOperator.conjugation_log_segment U hu ((Λ⁻¹ : ℂ) • A w) hA
  have hseg' : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) •
      (((Λ⁻¹ : ℂ) • TraceOperator.conjugation U (A w)).operator)) := by
    simpa only [map_smul] using hseg
  have h := fixedProjectionCompression_log_segment (P z) _
    hP hscaledcomm hseg'
  simpa only [fixedNuclearBlock, TraceOperator.compression_operator,
    TraceOperator.operator_smul, ← fixedProjectionCompressionLinear_apply, map_smul] using h

theorem fixedNuclearBlock_trace_spectralLog
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (z w : ℂ) [FiniteDimensional ℂ (P z).range]
    (hP : P z * P z = P z) (hQ : P w * P w = P w)
    (hc : (A w).operator * P w = P w * (A w).operator)
    (hu : IsUnit (projectionTransport (P z) (P w))) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (A w).operator))) :
    operatorTrace (TraceOperator.spectralLog (fixedNuclearBlock A P z w) Λ).operator =
      operatorTrace (TraceOperator.compLeft (P w) (TraceOperator.spectralLog (A w) Λ)).operator := by
  let U := projectionTransport (P z) (P w)
  have hcomm : (TraceOperator.conjugation U (A w)).operator * P z =
      P z * (TraceOperator.conjugation U (A w)).operator :=
    projectionTransport_conjugate_commutes (P z) (P w) (A w).operator hP hQ hc hu
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) •
      (TraceOperator.conjugation U (A w)).operator)) := by
    simpa only [map_smul, TraceOperator.operator_smul] using
      TraceOperator.conjugation_log_segment U hu ((Λ⁻¹ : ℂ) • A w) hA
  change operatorTrace (TraceOperator.spectralLog
    (TraceOperator.compression (P z) (TraceOperator.conjugation U (A w))) Λ).operator = _
  rw [TraceOperator.trace_spectralLog_compression (P z) _ hP hcomm Λ hseg,
    ← TraceOperator.conjugation_spectralLog U hu (A w) Λ hA]
  exact TraceOperator.trace_projectionTransport_corner (P z) (P w) hP hQ hu
    (TraceOperator.spectralLog (A w) Λ)

theorem fixedNuclearBlock_trace_split
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (z w : ℂ) [FiniteDimensional ℂ (P z).range]
    (hP : P z * P z = P z) (hQ : P w * P w = P w)
    (hc : (A w).operator * P w = P w * (A w).operator)
    (hu : IsUnit (projectionTransport (P z) (P w))) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (A w).operator)))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) •
      (complementaryNuclearFamily A P w).operator))) :
    operatorTrace (TraceOperator.spectralLog (A w) Λ).operator =
      operatorTrace (TraceOperator.spectralLog (fixedNuclearBlock A P z w) Λ).operator +
      operatorTrace (TraceOperator.spectralLog (complementaryNuclearFamily A P w) Λ).operator := by
  rw [fixedNuclearBlock_trace_spectralLog A P z w hP hQ hc hu Λ hA]
  exact TraceOperator.spectralLog_trace_split (A w) (P w) hQ hc Λ hA hC

def HasLocalFiniteNuclearResolution (A : ℂ → TraceOperator H H) (s Λ : ℝ) : Prop :=
  ∃ (P : ℂ → H →L[ℂ] H) (hfin : FiniteDimensional ℂ (P (s : ℂ)).range),
    AnalyticAt ℂ P (s : ℂ) ∧
    P (s : ℂ) =
      (positiveSpectralSubspace ((A (s : ℂ)).operator - (Λ : ℂ) • 1)).starProjection ∧
    (∀ᶠ w in 𝓝 (s : ℂ), P w * P w = P w ∧
      (A w).operator * P w = P w * (A w).operator ∧
      FiniteDimensional ℂ (P w).range ∧ Module.finrank ℂ (P w).range =
        Module.finrank ℂ (positiveSpectralSubspace ((A (s : ℂ)).operator -
          (Λ : ℂ) • 1))) ∧
    (letI := hfin; AnalyticAt ℂ (fixedNuclearBlock A P (s : ℂ)) (s : ℂ)) ∧
    (∀ᶠ w in 𝓝 (s : ℂ), IsUnit (projectionTransport (P (s : ℂ)) (P w))) ∧
    (∀ᶠ w in 𝓝 (s : ℂ), ∀ q ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) • (complementaryNuclearFamily A P w).operator))) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ᶠ w in 𝓝 (s : ℂ),
      ‖TraceOperator.spectralLog (complementaryNuclearFamily A P w) Λ‖ ≤ M) ∧
    Tendsto (fun w => (operatorTrace (TraceOperator.spectralLog
      (complementaryNuclearFamily A P w) Λ).operator).im) (𝓝 (s : ℂ)) (𝓝 0)

theorem exists_localFiniteNuclearResolution {A : ℂ → TraceOperator H H} {s : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (A (t : ℂ)).operator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hreg : (Λ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator) :
    HasLocalFiniteNuclearResolution A s Λ := by
  obtain ⟨P, hP, hbase, hprop, _hdiff, hseg, hbound, hlimit⟩ :=
    exists_localFiniteProjection_complementaryLog hA hreal hΛ hreg
  have hP₀ := hprop.self_of_nhds.1
  let := hprop.self_of_nhds.2.2.1
  exact ⟨P, inferInstance, hP, hbase, hprop, analyticAt_fixedNuclearBlock hA hP hP₀,
    eventually_projectionTransport_isUnit hP hP₀, hseg, hbound, hlimit⟩

end HighDimensionalNeumannPolya
