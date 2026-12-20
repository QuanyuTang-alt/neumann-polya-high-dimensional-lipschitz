module

public import HighDimensionalNeumannPolya.LocalPairStrip
public import HighDimensionalNeumannPolya.FiniteCompressedMeasuredAssembly

/-! Estimates for real nonnegative traces from the two or four
assignments of analytic signs. Different assignments may use different
directions and different neighborhoods of the density support. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {n : ℕ} {H K G J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
  [FiniteDimensional ℂ G] [FiniteDimensional ℂ J]

def stripTrace (L : K →L[ℂ] K) (a : ℝ) : ℝ :=
  (operatorTrace (compressedPositiveResolvent L a)).re

def stripPair (L : K →L[ℂ] K) (M : J →L[ℂ] J) (U : J →L[ℂ] K) (a : ℝ) : ℝ :=
  (positiveCompressedPairTrace L M U a).re

theorem stripTrace_nonneg {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ stripTrace L a :=
  operatorTrace_nonneg_of_nonneg (compressedPositiveResolvent_nonneg_le_one hL ha).1

omit [FiniteDimensional ℂ H] in
theorem integrable_stripTrace {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {A : P → H →L[ℂ] H} (hm : Measurable A) (hA : ∀ p, IsSelfAdjoint (A p))
    (C : K →L[ℂ] H) {ρ : P → ℝ} (hρ : Integrable ρ μ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun p => ρ p * stripTrace (compressedResolvent (A p) C) a) μ := by
  have hi : Integrable (fun p => (ρ p : ℂ)) μ := Complex.ofRealCLM.integrable_comp hρ
  have hb := (integrable_compressedPositiveTrace_of_signed μ
    (fun p => compressedResolvent_selfAdjoint (hA p) C) (ρ := ρ) ha
    (integrable_density_signedCompressedTrace μ hm hA C hi ha (by norm_num))
    (integrable_density_signedCompressedTrace μ hm hA C hi ha (by norm_num))).re
  exact hb.congr (Eventually.of_forall fun p => by simp [stripTrace])

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
theorem integrable_stripPair {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {A : P → H →L[ℂ] H} (hm : Measurable A) (hA : ∀ p, IsSelfAdjoint (A p))
    (C : K →L[ℂ] H) {B : P → G →L[ℂ] G} (hn : Measurable B)
    (hB : ∀ p, IsSelfAdjoint (B p)) (D : J →L[ℂ] G) (U : J →L[ℂ] K)
    {ρ : P → ℝ} (hρ : Integrable ρ μ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun p => ρ p * stripPair (compressedResolvent (A p) C)
      (compressedResolvent (B p) D) U a) μ := by
  have hi : Integrable (fun p => (ρ p : ℂ)) μ := Complex.ofRealCLM.integrable_comp hρ
  have hb := (integrable_positiveCompressedPairTrace_of_signed μ
    (fun p => compressedResolvent_selfAdjoint (hA p) C)
    (fun p => compressedResolvent_selfAdjoint (hB p) D) U (ρ := ρ) ha
    (integrable_density_signedCompressedPairTrace μ hm hn hA hB C D U hi ha (by norm_num) (by norm_num))
    (integrable_density_signedCompressedPairTrace μ hm hn hA hB C D U hi ha (by norm_num) (by norm_num))
    (integrable_density_signedCompressedPairTrace μ hm hn hA hB C D U hi ha (by norm_num) (by norm_num))
    (integrable_density_signedCompressedPairTrace μ hm hn hA hB C D U hi ha (by norm_num) (by norm_num))).re
  exact hb.congr (Eventually.of_forall fun p => by simp [stripPair])

theorem local_stripTrace_bound
    {ρ : ParameterSpace (n+1) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hp : ∀ p, 0 ≤ ρ p) {A : ParameterSpace (n+1) → H →L[ℂ] H} (hm : Measurable A)
    (hA : ∀ p, IsSelfAdjoint (A p)) (C : K →L[ℂ] H)
    {a κ h R : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hs : ∀ σ : ℝ, |σ| = 1 → ∃ v Q, ‖v‖ = 1 ∧ IsOpen Q ∧ Convex ℝ Q ∧
      tsupport (fun x => (ρ x : ℂ)) ⊆ Q ∧ SignedStripOn A v Q σ κ h ∧
      parameterDirectionalDensityCost volume (fun x => (ρ x : ℂ)) v κ h 1 ≤ R) :
    (∫ p, ρ p * stripTrace (compressedResolvent (A p) C) a) ≤
      singleStripConstant * a * hilbertSchmidtNorm C ^ 2 * R := by
  have hi : Integrable (fun p => (ρ p : ℂ)) volume := Complex.ofRealCLM.integrable_comp
    (hρ.continuous.integrable_of_hasCompactSupport hc)
  have hb := (integral_compressedPositiveTrace_le_two_signed_averages volume
    (fun p => compressedResolvent_selfAdjoint (hA p) C) hp ha
    (integrable_density_signedCompressedTrace volume hm hA C hi ha (by norm_num))
    (integrable_density_signedCompressedTrace volume hm hA C hi ha (by norm_num))).2
  have he (σ : ℝ) (hσ : |σ| = 1) :
      ‖∫ p, (ρ p : ℂ) * operatorTrace
        (signedDampedResolvent (compressedResolvent (A p) C) a σ)‖ ≤
          singleStripConstant * a * hilbertSchmidtNorm C ^ 2 * R := by
    obtain ⟨v,Q,hv,ho,hq,hsub,hl,hcost⟩ := hs σ hσ
    exact (local_signed_trace_estimate (Complex.ofRealCLM.contDiff.comp hρ)
      (hc.comp_left (g := Complex.ofReal) (by simp)) hm hA C ha hσ hκ hh hh1
      hv ho hq hsub hl).trans (mul_le_mul_of_nonneg_left hcost
        (by have := singleStripConstant_pos; positivity))
  exact hb.trans (by linarith only [he (-1) (by norm_num), he 1 (by norm_num)])

theorem local_stripPair_bound
    {ρ : ParameterSpace (n+1) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hp : ∀ p, 0 ≤ ρ p) {A : ParameterSpace (n+1) → H →L[ℂ] H} (hm : Measurable A)
    (hA : ∀ p, IsSelfAdjoint (A p)) (C : K →L[ℂ] H)
    {B : ParameterSpace (n+1) → G →L[ℂ] G} (hn : Measurable B)
    (hB : ∀ p, IsSelfAdjoint (B p)) (D : J →L[ℂ] G) (U : J →L[ℂ] K)
    {a κ h R : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hs : ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → ∃ v Q, ‖v‖ = 1 ∧ IsOpen Q ∧ Convex ℝ Q ∧
      tsupport (fun x => (ρ x : ℂ)) ⊆ Q ∧ SignedStripOn A v Q σ κ h ∧ SignedStripOn B v Q τ κ h ∧
      parameterDirectionalDensityCost volume (fun x => (ρ x : ℂ)) v κ h 2 ≤ R) :
    (∫ p, ρ p * stripPair (compressedResolvent (A p) C) (compressedResolvent (B p) D) U a) ≤
      pairStripConstant * a ^ 2 * hilbertSchmidtNorm (columnInteraction C U D) ^ 2 * R := by
  have hb := (integral_positiveCompressedPairTrace_le_four_measured_signed_averages volume
    hm hn hA hB C D U (hρ.continuous.integrable_of_hasCompactSupport hc) hp ha).2
  have he (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
      ‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (compressedResolvent (A p) C)
        (compressedResolvent (B p) D) U a σ τ‖ ≤
          pairStripConstant * a ^ 2 * hilbertSchmidtNorm (columnInteraction C U D) ^ 2 * R := by
    obtain ⟨v,Q,hv,ho,hq,hsub,hl,hr,hcost⟩ := hs σ τ hσ hτ
    exact (local_pair_trace_estimate (Complex.ofRealCLM.contDiff.comp hρ)
      (hc.comp_left (g := Complex.ofReal) (by simp)) hm hA C hn hB D U ha hσ hτ hκ hh hh1
      hv ho hq hsub hl hr).trans (mul_le_mul_of_nonneg_left hcost
        (by have := pairStripConstant_pos; positivity))
  apply hb.trans
  linarith only [he (-1) (-1) (by norm_num) (by norm_num),
    he (-1) 1 (by norm_num) (by norm_num), he 1 (-1) (by norm_num) (by norm_num),
    he 1 1 (by norm_num) (by norm_num)]

end HighDimensionalNeumannPolya
