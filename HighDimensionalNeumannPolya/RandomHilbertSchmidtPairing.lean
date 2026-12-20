module

public import HighDimensionalNeumannPolya.WeakOperatorProducts

/-!
Genuine integrability and trace control for two random Hilbert--Schmidt
factors. Both factors may depend on the same angular frame, with no
independence assumption. Other factors need only bounded operator norm.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

theorem integrable_sq_of_lintegral_sq_le (μ : Measure α) {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hsq : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal C) :
    MemLp f 2 μ ∧ Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ C := by
  have hi : Integrable (fun x => f x ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsq)
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hsq
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hsq

theorem integral_nonneg_product_le_sqrt (μ : Measure α) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfsq : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal C)
    (hgsq : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ≤ ENNReal.ofReal D) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤ Real.sqrt C * Real.sqrt D := by
  have hF := integrable_sq_of_lintegral_sq_le μ hf hC hfsq
  have hG := integrable_sq_of_lintegral_sq_le μ hg hD hgsq
  have hi : Integrable (fun x => f x * g x) μ := by
    convert hF.1.integrable_mul hG.1 using 1
  have h : (∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
    have hF' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by norm_num; exact hF.1
    have hG' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by norm_num; exact hG.1
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hfn) (Filter.Eventually.of_forall hgn) hF' hG'
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh
  exact ⟨hi, h.trans (mul_le_mul (Real.sqrt_le_sqrt hF.2.2)
    (Real.sqrt_le_sqrt hG.2.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem random_hilbertSchmidt_pairing_trace_le (μ : Measure α)
    (S T Y Z : α → H →L[ℂ] H)
    (hmS : WeaklyMeasurableOperators S) (hmT : WeaklyMeasurableOperators T)
    (hmY : WeaklyMeasurableOperators Y) (hmZ : WeaklyMeasurableOperators Z)
    {C D y z : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hS : (∫⁻ x, hilbertSchmidtSq (S x) ∂μ) ≤ ENNReal.ofReal C)
    (hT : (∫⁻ x, hilbertSchmidtSq (T x) ∂μ) ≤ ENNReal.ofReal D)
    (hnY : ∀ x, ‖Y x‖ ≤ y) (hnZ : ∀ x, ‖Z x‖ ≤ z) :
    (∀ᵐ x ∂μ, IsTraceClass (S x * Y x * T x * Z x)) ∧
      Integrable (fun x => operatorTrace (S x * Y x * T x * Z x)) μ ∧
      (∫ x, ‖operatorTrace (S x * Y x * T x * Z x)‖ ∂μ) ≤
        y * z * Real.sqrt C * Real.sqrt D := by
  have hSclass : ∀ᵐ x ∂μ, IsHilbertSchmidt (S x) :=
    ae_lt_top hmS.hilbertSchmidtSq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS)
  have hTclass : ∀ᵐ x ∂μ, IsHilbertSchmidt (T x) :=
    ae_lt_top hmT.hilbertSchmidtSq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT)
  have hclass : ∀ᵐ x ∂μ, IsTraceClass (S x * Y x * T x * Z x) := by
    filter_upwards [hSclass, hTclass] with x hxS hxT
    exact (twoPositionFactors_traceNorm_le hxS hxT (Y x) (Z x)).1
  have hmeas := (((hmS.mul hmY).mul hmT).mul hmZ).trace μ hclass
  have hf : Measurable (fun x => hilbertSchmidtNorm (S x)) :=
    Real.continuous_sqrt.measurable.comp hmS.hilbertSchmidtSq.ennreal_toReal
  have hg : Measurable (fun x => hilbertSchmidtNorm (T x)) :=
    Real.continuous_sqrt.measurable.comp hmT.hilbertSchmidtSq.ennreal_toReal
  have hfsq : (∫⁻ x, ENNReal.ofReal (hilbertSchmidtNorm (S x) ^ 2) ∂μ) ≤ ENNReal.ofReal C :=
    (lintegral_mono fun x => by rw [hilbertSchmidtNorm_sq]; exact ENNReal.ofReal_toReal_le).trans hS
  have hgsq : (∫⁻ x, ENNReal.ofReal (hilbertSchmidtNorm (T x) ^ 2) ∂μ) ≤ ENNReal.ofReal D :=
    (lintegral_mono fun x => by rw [hilbertSchmidtNorm_sq]; exact ENNReal.ofReal_toReal_le).trans hT
  have hp := integral_nonneg_product_le_sqrt μ hf hg
    (fun x => hilbertSchmidtNorm_nonneg (S x)) (fun x => hilbertSchmidtNorm_nonneg (T x))
    hC hD hfsq hgsq
  have hpoint : ∀ᵐ x ∂μ, ‖operatorTrace (S x * Y x * T x * Z x)‖ ≤
      (y * z) * (hilbertSchmidtNorm (S x) * hilbertSchmidtNorm (T x)) := by
    filter_upwards [hSclass, hTclass] with x hxS hxT
    have h := twoPositionFactors_traceNorm_le hxS hxT (Y x) (Z x)
    apply ((norm_operatorTrace_le_traceNorm h.1).trans h.2).trans
    have hn := mul_le_mul (hnY x) (hnZ x) (norm_nonneg _) hy
    nlinarith only [mul_le_mul_of_nonneg_right hn
      (mul_nonneg (hilbertSchmidtNorm_nonneg (S x)) (hilbertSchmidtNorm_nonneg (T x)))]
  have hi := (hp.1.const_mul (y * z)).mono' hmeas hpoint
  refine ⟨hclass, hi, ?_⟩
  have hn := integral_mono_ae hi.norm (hp.1.const_mul (y * z)) hpoint
  rw [integral_const_mul] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_left hp.2 (mul_nonneg hy hz)).trans_eq (by ring))

omit [CompleteSpace H] [SeparableSpace H] in
theorem probability_hilbertSchmidtSq_le_of_norm (μ : Measure α) [IsProbabilityMeasure μ]
    (T : α → H →L[ℂ] H) (hT : ∀ x, IsHilbertSchmidt (T x))
    {c B : ℝ} (_hc : 0 ≤ c) (hB : 0 ≤ B)
    (hnT : ∀ x, hilbertSchmidtNorm (T x) ≤ c * Real.sqrt B) :
    (∫⁻ x, hilbertSchmidtSq (T x) ∂μ) ≤ ENNReal.ofReal (c ^ 2 * B) := by
  have hpoint (x : α) : hilbertSchmidtSq (T x) ≤ ENNReal.ofReal (c ^ 2 * B) := by
    rw [← ENNReal.ofReal_toReal (hT x).ne, ← hilbertSchmidtNorm_sq]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_self_le_mul_self (hilbertSchmidtNorm_nonneg (T x)) (hnT x)
    nlinarith only [h, Real.sq_sqrt hB]
  exact (lintegral_mono hpoint).trans_eq (by simp only [lintegral_const, measure_univ, mul_one])

theorem random_hilbertSchmidt_pairing_rate (μ : Measure α)
    (S T Y Z : α → H →L[ℂ] H)
    (hmS : WeaklyMeasurableOperators S) (hmT : WeaklyMeasurableOperators T)
    (hmY : WeaklyMeasurableOperators Y) (hmZ : WeaklyMeasurableOperators Z)
    {C D B y z d : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hd : 0 < d)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hS : (∫⁻ x, hilbertSchmidtSq (S x) ∂μ) ≤ ENNReal.ofReal (C * B / d))
    (hT : (∫⁻ x, hilbertSchmidtSq (T x) ∂μ) ≤ ENNReal.ofReal (D * B))
    (hnY : ∀ x, ‖Y x‖ ≤ y) (hnZ : ∀ x, ‖Z x‖ ≤ z) :
    (∀ᵐ x ∂μ, IsTraceClass (S x * Y x * T x * Z x)) ∧
      Integrable (fun x => operatorTrace (S x * Y x * T x * Z x)) μ ∧
      (∫ x, ‖operatorTrace (S x * Y x * T x * Z x)‖ ∂μ) ≤
        y * z * Real.sqrt C * Real.sqrt D * B / Real.sqrt d := by
  have h := random_hilbertSchmidt_pairing_trace_le μ S T Y Z hmS hmT hmY hmZ
    (by positivity : 0 ≤ C * B / d) (mul_nonneg hD hB) hy hz hS hT hnY hnZ
  refine ⟨h.1, h.2.1, h.2.2.trans_eq ?_⟩
  rw [Real.sqrt_div (mul_nonneg hC hB), Real.sqrt_mul hC, Real.sqrt_mul hD]
  calc
    _ = y * z * Real.sqrt C * Real.sqrt D * Real.sqrt B ^ 2 / Real.sqrt d := by ring
    _ = _ := by rw [Real.sq_sqrt hB]

end HighDimensionalNeumannPolya
