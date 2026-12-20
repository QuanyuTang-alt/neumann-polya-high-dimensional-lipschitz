module

public import HighDimensionalNeumannPolya.WeightedCutoffTraceProducts

/-!
One polynomial majorant for both cutoff trace paths. The real-variable
lemma absorbs the lower-order scalar and quadratic terms. The operator
lemmas retain the genuine weighted resolvents and exact zero trace.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

def cutoffTraceParameterWeight (M u : ℝ) : ℝ :=
  (1 + M) ^ 12 * u⁻¹ ^ 11

theorem cutoffTraceParameterWeight_nonneg (M u : ℝ) (hu : 0 < u) :
    0 ≤ cutoffTraceParameterWeight M u := by
  unfold cutoffTraceParameterWeight
  positivity

theorem cutoffTraceParameterWeight_dominates {M u : ℝ}
    (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1)
    {p q : ℕ} (hp : p ≤ 12) (hq : q ≤ 11) :
    (1 + M) ^ p * u⁻¹ ^ q ≤ cutoffTraceParameterWeight M u := by
  have hm : 1 ≤ 1 + M := by linarith only [hM]
  have hi : 1 ≤ u⁻¹ := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le hu hu1
  exact mul_le_mul (pow_le_pow_right₀ hm hp) (pow_le_pow_right₀ hi hq)
    (pow_nonneg (inv_nonneg.mpr hu.le) _) (pow_nonneg (by linarith only [hM]) _)

theorem cutoffTrace_exponential_square_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.exp (-r * (n : ℝ)) ^ 2 ≤ Real.exp (-r * (n : ℝ)) := by
  have he : Real.exp (-r * (n : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hr (Nat.cast_nonneg n)])
  nlinarith only [he, (Real.exp_pos (-r * (n : ℝ))).le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

set_option maxHeartbeats 800000 in
theorem weightedResolvent_first_segment_parameter_bound
    (T G P U F : H →L[ℂ] H) (α β : ℂ)
    (hθ : IsUnit (1 - α • (T + β • U))) (hT : IsUnit (1 - α • T))
    (hF : IsUnit F) (hU : IsTraceClass U) (hUzero : operatorTrace U = 0)
    (hlin : IsTraceClass (P * (G - 1) * U))
    (hD : IsHilbertSchmidt (Ring.inverse F *
      (relativeResolvent (α • T) - 1 - P * (G - 1)) * Ring.inverse F))
    (hA : IsHilbertSchmidt (F * U * F))
    {M u B r α₀ K A₀ D₀ L₀ : ℝ}
    (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hα₀ : 0 ≤ α₀) (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hD₀ : 0 ≤ D₀) (hL₀ : 0 ≤ L₀)
    (n : ℕ) (hα : ‖α‖ ≤ α₀) (hβ : ‖β‖ ≤ 1)
    (hRθ : ‖Ring.inverse F * relativeResolvent (α • (T + β • U)) *
      Ring.inverse F‖ ≤ K * u⁻¹)
    (hR : ‖Ring.inverse F * relativeResolvent (α • T) * Ring.inverse F‖ ≤ K * u⁻¹)
    (hAb : hilbertSchmidtNorm (F * U * F) ≤
      A₀ * (1 + M) ^ 2 * Real.exp (-r * (n : ℝ)) * Real.sqrt B)
    (hDb : hilbertSchmidtNorm (Ring.inverse F *
      (relativeResolvent (α • T) - 1 - P * (G - 1)) * Ring.inverse F) ≤
        D₀ * (1 + M) ^ 10 * u⁻¹ ^ 11 * Real.exp (-r * (n : ℝ)) * Real.sqrt B)
    (hLb : ‖operatorTrace (P * (G - 1) * U)‖ ≤
      L₀ * (1 + M) ^ 4 * u⁻¹ ^ 2 * Real.exp (-r * (n : ℝ)) * B) :
    ‖operatorTrace (relativeResolvent (α • (T + β • U)) * U)‖ ≤
      (L₀ + D₀ * A₀ + α₀ * K ^ 2 * A₀ ^ 2) *
        cutoffTraceParameterWeight M u * Real.exp (-r * (n : ℝ)) * B := by
  let e := Real.exp (-r * (n : ℝ))
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he2 : e ^ 2 ≤ e := cutoffTrace_exponential_square_le hr n
  have hlow := cutoffTraceParameterWeight_dominates hM hu hu1
    (by norm_num : 4 ≤ 12) (by norm_num : 2 ≤ 11)
  have hweight := cutoffTraceParameterWeight_nonneg M u hu
  have hAnorm0 := hilbertSchmidtNorm_nonneg (F * U * F)
  have hprod : hilbertSchmidtNorm (Ring.inverse F *
      (relativeResolvent (α • T) - 1 - P * (G - 1)) * Ring.inverse F) *
        hilbertSchmidtNorm (F * U * F) ≤
      (D₀ * A₀) * cutoffTraceParameterWeight M u * e * B := by
    apply (mul_le_mul hDb hAb (hilbertSchmidtNorm_nonneg _) (by positivity)).trans
    calc
      _ = (D₀ * A₀) * cutoffTraceParameterWeight M u * e ^ 2 * (Real.sqrt B) ^ 2 := by
        unfold cutoffTraceParameterWeight
        ring
      _ = (D₀ * A₀) * cutoffTraceParameterWeight M u * e ^ 2 * B := by
        rw [Real.sq_sqrt hB]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he2 (by positivity)) hB
  have hquad : ‖α‖ * ‖β‖ *
      ‖Ring.inverse F * relativeResolvent (α • (T + β • U)) * Ring.inverse F‖ *
        ‖Ring.inverse F * relativeResolvent (α • T) * Ring.inverse F‖ *
          hilbertSchmidtNorm (F * U * F) ^ 2 ≤
      (α₀ * K ^ 2 * A₀ ^ 2) * cutoffTraceParameterWeight M u * e * B := by
    calc
      _ ≤ α₀ * 1 * (K * u⁻¹) * (K * u⁻¹) *
          (A₀ * (1 + M) ^ 2 * e * Real.sqrt B) ^ 2 := by
        gcongr
      _ = (α₀ * K ^ 2 * A₀ ^ 2) * ((1 + M) ^ 4 * u⁻¹ ^ 2) * e ^ 2 * B := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hB]
        ring
      _ ≤ (α₀ * K ^ 2 * A₀ ^ 2) * cutoffTraceParameterWeight M u * e * B := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hlow (by positivity)) he2
            (sq_nonneg e) (by positivity)) hB
  have hl : ‖operatorTrace (P * (G - 1) * U)‖ ≤
      L₀ * cutoffTraceParameterWeight M u * e * B := by
    apply hLb.trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hL₀) he0) hB
  exact (weightedResolvent_first_segment_trace_bound T G P U F α β hθ hT hF hU
    hUzero hlin hD hA).trans
      ((add_le_add (add_le_add hl hprod) hquad).trans_eq (by ring))

omit [SeparableSpace H] in
theorem weightedResolvent_second_segment_parameter_bound
    (R Y F : H →L[ℂ] H) (hF : IsUnit F) (hY : IsTraceClass (F * Y * F))
    {M u B K C r : ℝ} (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C) (n : ℕ)
    (hR : ‖Ring.inverse F * R * Ring.inverse F‖ ≤ K * u⁻¹)
    (hYb : traceNorm (F * Y * F) ≤ C * (1 + M) ^ 4 * Real.exp (-r * (n : ℝ)) * B) :
    ‖operatorTrace (R * Y)‖ ≤
      (K * C) * cutoffTraceParameterWeight M u * Real.exp (-r * (n : ℝ)) * B := by
  have hlow := cutoffTraceParameterWeight_dominates hM hu hu1
    (by norm_num : 4 ≤ 12) (by norm_num : 1 ≤ 11)
  apply (weightedResolvent_nuclear_trace_bound R Y F hF hY).2.trans
  calc
    _ ≤ (K * u⁻¹) * (C * (1 + M) ^ 4 * Real.exp (-r * (n : ℝ)) * B) :=
      mul_le_mul hR hYb ENNReal.toReal_nonneg (by positivity)
    _ = (K * C) * ((1 + M) ^ 4 * u⁻¹ ^ 1) * Real.exp (-r * (n : ℝ)) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (mul_nonneg hK hC))
        (Real.exp_pos _).le) hB

end HighDimensionalNeumannPolya
