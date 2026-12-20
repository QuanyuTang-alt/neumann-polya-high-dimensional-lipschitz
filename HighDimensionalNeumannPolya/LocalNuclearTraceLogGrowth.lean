module

public import HighDimensionalNeumannPolya.FiniteTraceLogDeterminant
public import HighDimensionalNeumannPolya.LocalFiniteDeterminantGrowth
public import HighDimensionalNeumannPolya.LowerThresholdComplementaryLog

/-!
An actual local finite determinant and the actual complementary logarithm
control the full nuclear trace. The imaginary part is uniformly bounded;
the full trace has at most logarithmic upper-half-plane growth. The lower
projection threshold and the original logarithm threshold remain separate.
-/

@[expose] public noncomputable section

open Module Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceOperator

theorem norm_trace_le (A : TraceOperator H H) : ‖operatorTrace A.operator‖ ≤ ‖A‖ := by
  have h := ENNReal.toReal_mono A.traceClass.nuclearNorm_lt_top.ne
    (ofReal_norm_operatorTrace_le_nuclearNorm A.operator)
  simpa only [norm_def, traceNorm, ENNReal.toReal_ofReal (norm_nonneg _)] using h

end TraceOperator

theorem localFiniteDeterminantGrowth_trace_bounds
    {A : ℂ → TraceOperator H H} {s ρ Λ : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ))
    (hself : IsSelfAdjoint (A (s : ℂ)).operator)
    (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ (A (s : ℂ)).operator)
    (hgrowth : HasLocalFiniteDeterminantGrowth A s ρ Λ) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ w in 𝓝 (s : ℂ), 0 < w.im →
      (∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • (A w).operator)) →
      ‖operatorTrace (TraceOperator.spectralLog (A w) Λ).operator‖ ≤
          C * (1 + |Real.log w.im|) ∧
        |(operatorTrace (TraceOperator.spectralLog (A w) Λ).operator).im| ≤ M := by
  obtain ⟨P, hfin, hP, hbase, hprop, _hB, hU, C, hC, hdet⟩ := hgrowth
  let := hfin
  have hΛ : 0 < Λ := hρ.trans_le hρΛ
  have hseg := lowerThreshold_eventually_complementaryNuclearFamily_log_segment
    hA hP hself hρ hρΛ hreg hbase
  obtain ⟨M, hM, hbound⟩ := lowerThreshold_complementarySpectralLog_locally_bounded
    hA hP hself hρ hρΛ hreg hbase
  let n := finrank ℂ (P (s : ℂ)).range
  let B := (n : ℝ) * Real.pi + M
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨C + B + 1, B + 1, by positivity, by positivity, ?_⟩
  filter_upwards [hprop, hU, hseg, hbound, hdet] with w hp hu hc hm hd
  intro him ha
  have hba := fixedNuclearBlock_positive_resolvents A P (s : ℂ) w
    hprop.self_of_nhds.1 hp.1 hp.2.1 hu ha
  have hsa : ∀ q ∈ Icc (0 : ℝ) 1, IsUnit (1 - (q : ℂ) •
      ((Λ⁻¹ : ℂ) • (A w).operator)) := by
    intro q hq
    simpa only [Complex.ofReal_inv] using
      resolvent_segment_isUnit_of_positive_resolvents _
        (positive_resolvents_real_smul (A w).operator ha (inv_pos.mpr hΛ)) hq.1
  have hsplit := fixedNuclearBlock_trace_split A P (s : ℂ) w
    hprop.self_of_nhds.1 hp.1 hp.2.1 hu Λ hsa hc
  have hf := TraceOperator.finite_trace_spectralLog_norm_le
    (Module.finBasis ℂ (P (s : ℂ)).range) (fixedNuclearBlock A P (s : ℂ) w) hΛ hba
  have hi := TraceOperator.finite_trace_spectralLog_abs_im_le
    (fixedNuclearBlock A P (s : ℂ) w) hΛ hba
  have hct : ‖operatorTrace (TraceOperator.spectralLog
      (complementaryNuclearFamily A P w) Λ).operator‖ ≤ M :=
    (TraceOperator.norm_trace_le _).trans hm
  have hci : |(operatorTrace (TraceOperator.spectralLog
      (complementaryNuclearFamily A P w) Λ).operator).im| ≤ M :=
    (Complex.abs_im_le_norm _).trans hct
  constructor
  · rw [hsplit]
    calc
      _ ≤ ‖operatorTrace (TraceOperator.spectralLog
          (fixedNuclearBlock A P (s : ℂ) w) Λ).operator‖ +
          ‖operatorTrace (TraceOperator.spectralLog
            (complementaryNuclearFamily A P w) Λ).operator‖ := norm_add_le _ _
      _ ≤ (|Real.log ‖fixedFiniteBlockDeterminant A P (s : ℂ)
          (Module.finBasis ℂ (P (s : ℂ)).range) Λ w‖| + (n : ℝ) * Real.pi) + M :=
        add_le_add hf hct
      _ ≤ C * (1 + |Real.log w.im|) + B :=
        by dsimp only [B]; linarith only [hd him]
      _ ≤ _ := by nlinarith only [hB, abs_nonneg (Real.log w.im),
        mul_nonneg hB.le (abs_nonneg (Real.log w.im))]
  · rw [hsplit, Complex.add_im]
    calc
      _ ≤ |(operatorTrace (TraceOperator.spectralLog
          (fixedNuclearBlock A P (s : ℂ) w) Λ).operator).im| +
          |(operatorTrace (TraceOperator.spectralLog
            (complementaryNuclearFamily A P w) Λ).operator).im| := abs_add_le _ _
      _ ≤ B := add_le_add hi hci
      _ ≤ B + 1 := (lt_add_one B).le

end HighDimensionalNeumannPolya
