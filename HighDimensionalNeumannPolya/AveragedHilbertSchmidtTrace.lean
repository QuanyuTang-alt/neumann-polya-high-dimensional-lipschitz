module

public import HighDimensionalNeumannPolya.AngularKernelMeasurability
public import HighDimensionalNeumannPolya.MixedProjectionTrace
public import Mathlib.MeasureTheory.Function.L2Space

/-!
First-moment trace control from an averaged intrinsic Hilbert--Schmidt
square. Almost-everywhere finiteness is proved before trace pairing.
Coordinate-summed pairings use finite Cauchy--Schwarz before estimation.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

theorem probability_integral_le_sqrt_of_lintegral_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (_hfn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : 0 ≤ C) (hsq : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ Real.sqrt C := by
  have hsqint : Integrable (fun x => f x ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsq)
  have hmem : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hsqint
  have hi : Integrable f μ := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmass : (∫ x, f x ^ 2 ∂μ) ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsqint
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hsq
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hsq
  let m := ∫ x, f x ∂μ
  have hpoint (x : α) : (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := by ring
  have hpos : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simp_rw [hpoint] at hpos
  have hdiffint : Integrable (fun x => f x ^ 2 - 2 * m * f x) μ := by
    apply (hsqint.sub (hi.const_mul (2 * m))).congr
    exact Filter.Eventually.of_forall fun _ => rfl
  rw [integral_add hdiffint (integrable_const _),
    integral_sub hsqint (hi.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hpos
  have hm : m ^ 2 ≤ C := by
    change 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hpos
    nlinarith only [hpos, hmass]
  refine ⟨hi, ?_⟩
  change m ≤ Real.sqrt C
  nlinarith only [hm, Real.sqrt_nonneg C, Real.sq_sqrt hC]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [CompleteSpace H] [SeparableSpace H] in
theorem averaged_hilbertSchmidtNorm_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : α → H →L[ℂ] H) (hm : Measurable (fun x => hilbertSchmidtSq (S x)))
    {K : ℝ} (hK : 0 ≤ K) (hsq : (∫⁻ x, hilbertSchmidtSq (S x) ∂μ) ≤ ENNReal.ofReal K) :
    (∀ᵐ x ∂μ, IsHilbertSchmidt (S x)) ∧
      Integrable (fun x => hilbertSchmidtNorm (S x)) μ ∧
      (∫ x, hilbertSchmidtNorm (S x) ∂μ) ≤ Real.sqrt K := by
  have hfinite : (∫⁻ x, hilbertSchmidtSq (S x) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsq
  have hclass : ∀ᵐ x ∂μ, IsHilbertSchmidt (S x) :=
    ae_lt_top hm hfinite
  have hnormm : Measurable (fun x => hilbertSchmidtNorm (S x)) :=
    Real.continuous_sqrt.measurable.comp hm.ennreal_toReal
  have hnormsq : (∫⁻ x, ENNReal.ofReal (hilbertSchmidtNorm (S x) ^ 2) ∂μ) ≤ ENNReal.ofReal K :=
    (lintegral_mono fun x => by rw [hilbertSchmidtNorm_sq]; exact ENNReal.ofReal_toReal_le).trans hsq
  have h := probability_integral_le_sqrt_of_lintegral_sq μ hnormm
    (fun x => hilbertSchmidtNorm_nonneg (S x)) hK hnormsq
  exact ⟨hclass, h.1, h.2⟩

omit [CompleteSpace H] [SeparableSpace H] in
theorem averaged_hilbertSchmidtNorm_rate
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : α → H →L[ℂ] H) (hm : Measurable (fun x => hilbertSchmidtSq (S x)))
    {C B d : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hsq : (∫⁻ x, hilbertSchmidtSq (S x) ∂μ) ≤ ENNReal.ofReal (C * B / d)) :
    (∀ᵐ x ∂μ, IsHilbertSchmidt (S x)) ∧
      Integrable (fun x => hilbertSchmidtNorm (S x)) μ ∧
      (∫ x, hilbertSchmidtNorm (S x) ∂μ) ≤
        Real.sqrt C * Real.sqrt B / Real.sqrt d := by
  have h := averaged_hilbertSchmidtNorm_le μ S hm (by positivity : 0 ≤ C * B / d) hsq
  refine ⟨h.1, h.2.1, ?_⟩
  exact h.2.2.trans_eq (by rw [Real.sqrt_div (mul_nonneg hC hB), Real.sqrt_mul hC])

omit [CompleteSpace H] [SeparableSpace H] in
theorem finite_hilbertSchmidt_squared_norm_bound {ι : Type*} [Fintype ι]
    (S : ι → H →L[ℂ] H) {K : ℝ} (hK : 0 ≤ K)
    (hsum : (∑ i, hilbertSchmidtSq (S i)) ≤ ENNReal.ofReal K) :
    (∀ i, IsHilbertSchmidt (S i)) ∧ (∑ i, hilbertSchmidtNorm (S i) ^ 2) ≤ K := by
  have hclass (i : ι) : IsHilbertSchmidt (S i) :=
    ((Finset.single_le_sum (fun j _ => (show (0 : ℝ≥0∞) ≤ hilbertSchmidtSq (S j) from zero_le))
      (Finset.mem_univ i)).trans hsum).trans_lt ENNReal.ofReal_lt_top
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_sum (fun i _ => (hclass i).ne), ENNReal.toReal_ofReal hK] at h
  exact ⟨hclass, by simpa only [hilbertSchmidtNorm_sq] using h⟩

theorem averaged_twoPositionFactors_trace_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S T Y Z : α → H →L[ℂ] H) (hm : Measurable (fun x => hilbertSchmidtSq (S x)))
    (hT : ∀ x, IsHilbertSchmidt (T x)) {K B c y z : ℝ}
    (hK : 0 ≤ K) (_hB : 0 ≤ B) (hc : 0 ≤ c) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsq : (∫⁻ x, hilbertSchmidtSq (S x) ∂μ) ≤ ENNReal.ofReal K)
    (hnT : ∀ x, hilbertSchmidtNorm (T x) ≤ c * Real.sqrt B)
    (hnY : ∀ x, ‖Y x‖ ≤ y) (hnZ : ∀ x, ‖Z x‖ ≤ z) :
    (∀ᵐ x ∂μ, IsTraceClass (S x * Y x * T x * Z x)) ∧
      (∫ x, ‖operatorTrace (S x * Y x * T x * Z x)‖ ∂μ) ≤
        y * z * c * Real.sqrt B * Real.sqrt K := by
  obtain ⟨hS, hiS, hnS⟩ := averaged_hilbertSchmidtNorm_le μ S hm hK hsq
  have hpoint : ∀ᵐ x ∂μ,
      ‖operatorTrace (S x * Y x * T x * Z x)‖ ≤
        (y * z * c * Real.sqrt B) * hilbertSchmidtNorm (S x) := by
    filter_upwards [hS] with x hx
    have hp := twoPositionFactors_traceNorm_le hx (hT x) (Y x) (Z x)
    apply ((norm_operatorTrace_le_traceNorm hp.1).trans hp.2).trans
    have h := mul_le_mul
      (mul_le_mul (hnY x) (hnZ x) (norm_nonneg _) hy)
      (hnT x) (hilbertSchmidtNorm_nonneg _) (mul_nonneg hy hz)
    nlinarith only [mul_le_mul_of_nonneg_right h (hilbertSchmidtNorm_nonneg (S x))]
  refine ⟨?_, ?_⟩
  · filter_upwards [hS] with x hx
    exact (twoPositionFactors_traceNorm_le hx (hT x) (Y x) (Z x)).1
  · have h := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hiS.const_mul (y * z * c * Real.sqrt B)) hpoint
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnS (by positivity))

theorem coordinate_twoPositionFactors_trace_le {ι : Type*} [Fintype ι]
    (S T : ι → H →L[ℂ] H) (hS : ∀ i, IsHilbertSchmidt (S i))
    (hT : ∀ i, IsHilbertSchmidt (T i)) (Y Z : H →L[ℂ] H) {C D B : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hnS : (∑ i, hilbertSchmidtNorm (S i) ^ 2) ≤ C * B)
    (hnT : (∑ i, hilbertSchmidtNorm (T i) ^ 2) ≤ D * B) :
    ‖∑ i, operatorTrace (S i * Y * T i * Z)‖ ≤
      ‖Y‖ * ‖Z‖ * Real.sqrt C * Real.sqrt D * B := by
  have h (i : ι) : ‖operatorTrace (S i * Y * T i * Z)‖ ≤
      (‖Y‖ * ‖Z‖) * (hilbertSchmidtNorm (S i) * hilbertSchmidtNorm (T i)) := by
    have hp := twoPositionFactors_traceNorm_le (hS i) (hT i) Y Z
    exact ((norm_operatorTrace_le_traceNorm hp.1).trans hp.2).trans_eq (by ring)
  calc
    _ ≤ ∑ i, ‖operatorTrace (S i * Y * T i * Z)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖Y‖ * ‖Z‖) * (hilbertSchmidtNorm (S i) * hilbertSchmidtNorm (T i)) :=
      Finset.sum_le_sum fun i _ => h i
    _ = (‖Y‖ * ‖Z‖) * ∑ i, hilbertSchmidtNorm (S i) * hilbertSchmidtNorm (T i) := by
      rw [Finset.mul_sum]
    _ ≤ (‖Y‖ * ‖Z‖) *
        (Real.sqrt (∑ i, hilbertSchmidtNorm (S i) ^ 2) *
          Real.sqrt (∑ i, hilbertSchmidtNorm (T i) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _) (by positivity)
    _ ≤ (‖Y‖ * ‖Z‖) * (Real.sqrt (C * B) * Real.sqrt (D * B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hnS) (Real.sqrt_le_sqrt hnT)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hD]
      calc
        _ = ‖Y‖ * ‖Z‖ * Real.sqrt C * Real.sqrt D * Real.sqrt B ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hB]

end HighDimensionalNeumannPolya
