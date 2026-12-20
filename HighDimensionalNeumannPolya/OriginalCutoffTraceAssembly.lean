module

public import HighDimensionalNeumannPolya.OriginalCutoffLogIntegration
public import HighDimensionalNeumannPolya.OriginalCutoffParameterProducts
public import HighDimensionalNeumannPolya.WeightedCutoffTraceParameterBounds

/-!
Assembly of the actual cutoff logarithm from its two weighted trace
paths. The spatial coefficient vanishes with the cutoff budget. The
constant depends only on the fixed source and resolvent budgets.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def cutoffTraceSpatialWeight (L : ℝ) : ℝ :=
  Real.sqrt L + L + cutoffOrdinaryCoefficient L

theorem cutoffTraceSpatialWeight_nonneg {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cutoffTraceSpatialWeight L :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) hL)
    (cutoffOrdinaryCoefficient_nonneg hL)

def cutoffTraceUniformConstant (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (C D Q R K Λ₀ : ℝ) : ℝ :=
  C ^ 2 * D * Q + Λ₀⁻¹ * R * C ^ 2 * Q +
    Λ₀⁻¹ * K ^ 2 * (C ^ 2 * Q) ^ 2 +
      K * (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * Q

theorem cutoffTraceUniformConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    {C D Q R K Λ₀ : ℝ} (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hK : 0 ≤ K) (hΛ₀ : 0 < Λ₀) :
    0 ≤ cutoffTraceUniformConstant ε ha C D Q R K Λ₀ := by
  unfold cutoffTraceUniformConstant
  positivity

theorem cutoffTrace_first_coefficient_le (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    {L C D Q R K Λ₀ : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hΛ₀ : 0 < Λ₀) :
    Real.sqrt L * C ^ 2 * D * Q +
        (Λ₀⁻¹ * R) * (Real.sqrt L * C ^ 2 * Q) +
          Λ₀⁻¹ * K ^ 2 * (Real.sqrt L * C ^ 2 * Q) ^ 2 ≤
      cutoffTraceUniformConstant ε ha C D Q R K Λ₀ * cutoffTraceSpatialWeight L := by
  have hs : Real.sqrt L ≤ cutoffTraceSpatialWeight L := by
    unfold cutoffTraceSpatialWeight
    linarith only [hL, cutoffOrdinaryCoefficient_nonneg hL]
  have hl : L ≤ cutoffTraceSpatialWeight L := by
    unfold cutoffTraceSpatialWeight
    linarith only [Real.sqrt_nonneg L, cutoffOrdinaryCoefficient_nonneg hL]
  have hw := cutoffTraceSpatialWeight_nonneg hL
  calc
    _ = (C ^ 2 * D * Q + Λ₀⁻¹ * R * C ^ 2 * Q) * Real.sqrt L +
        (Λ₀⁻¹ * K ^ 2 * (C ^ 2 * Q) ^ 2) * L := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hL]
      ring
    _ ≤ (C ^ 2 * D * Q + Λ₀⁻¹ * R * C ^ 2 * Q) * cutoffTraceSpatialWeight L +
        (Λ₀⁻¹ * K ^ 2 * (C ^ 2 * Q) ^ 2) * cutoffTraceSpatialWeight L :=
      add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
        (mul_le_mul_of_nonneg_left hl (by positivity))
    _ ≤ _ := by
      unfold cutoffTraceUniformConstant
      nlinarith only [mul_nonneg
        (show 0 ≤ K * (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * Q by positivity) hw]

theorem cutoffTrace_second_coefficient_le (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    {L C D Q R K Λ₀ : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hΛ₀ : 0 < Λ₀) :
    K * (cutoffOrdinaryCoefficient L *
        (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * Q) ≤
      cutoffTraceUniformConstant ε ha C D Q R K Λ₀ * cutoffTraceSpatialWeight L := by
  have hl : cutoffOrdinaryCoefficient L ≤ cutoffTraceSpatialWeight L := by
    unfold cutoffTraceSpatialWeight
    linarith only [Real.sqrt_nonneg L, hL]
  have hw := cutoffTraceSpatialWeight_nonneg hL
  calc
    _ = (K * (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * Q) *
        cutoffOrdinaryCoefficient L := by ring
    _ ≤ (K * (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * Q) *
        cutoffTraceSpatialWeight L := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by
      unfold cutoffTraceUniformConstant
      nlinarith only [mul_nonneg
        (show 0 ≤ C ^ 2 * D * Q + Λ₀⁻¹ * R * C ^ 2 * Q +
          Λ₀⁻¹ * K ^ 2 * (C ^ 2 * Q) ^ 2 by positivity) hw]

variable {d : ℕ} {Ω : Opens (Point d)} {L : ℝ} {f : Point d → ℝ}

set_option maxHeartbeats 1000000 in
theorem originalCutoffTraceLogDifference_parameter_bound
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f)
    (hL : 0 ≤ L) (ε : ℝ≥0) {a t Λ Λ₀ M u C D Q R K : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1)
    (_hC : 0 ≤ C) (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hB : 0 ≤ relativeHeatMass Ω hfinite) (n : ℕ)
    (w : FreeL2 d →L[ℂ] FreeL2 d)
    (v : SupportedComplexSourceFactor ε t d)
    (hF : IsUnit ((originalAnalyticWeightSymbol (d := d) ε ((d : ℝ) / 2) t).operator volume))
    (hproducts :
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      let U := w * originalCutoffDisplacementChange hf ε ha ht * w
      let Y := w * originalCutoffOrdinaryChange hf hL ε ha ht * w
      let e := Real.exp (-sourceColumnWordRate ε * (n : ℝ))
      IsTraceClass U ∧ operatorTrace U = 0 ∧ IsHilbertSchmidt (F * U * F) ∧
        hilbertSchmidtNorm (F * U * F) ≤ Real.sqrt L * C ^ 2 * Q *
          (1 + M) ^ 2 * e * Real.sqrt (relativeHeatMass Ω hfinite) ∧
        IsTraceClass (F * Y * F) ∧ traceNorm (F * Y * F) ≤
          cutoffOrdinaryCoefficient L * (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 *
            Q * (1 + M) ^ 4 * e * relativeHeatMass Ω hfinite ∧
        IsTraceClass (positionProjection Ω * v.symbol.operator volume * U) ∧
        ‖operatorTrace (positionProjection Ω * v.symbol.operator volume * U)‖ ≤
          Real.sqrt L * C ^ 2 * D * Q * (1 + M) ^ 4 * u⁻¹ ^ 2 *
            e * relativeHeatMass Ω hfinite)
    (hcorrection :
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      let T := w * originalSignedNumerator Ω ε ha ht * w
      let E := Ring.inverse F * (relativeResolvent ((Λ⁻¹ : ℂ) • T) -
        1 - positionProjection Ω * v.symbol.operator volume) * Ring.inverse F
      IsHilbertSchmidt E ∧ hilbertSchmidtNorm E ≤
        (Λ₀⁻¹ * R) * (1 + M) ^ 10 * u⁻¹ ^ 11 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
            Real.sqrt (relativeHeatMass Ω hfinite))
    (hpaths :
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ q : ℝ, 0 < q →
        ∀ Z ∈ ({originalCutoffFirstSegment hf ε ha ht θ,
          originalCutoffSecondSegment hf hL ε ha ht θ} : Set (FreeL2 d →L[ℂ] FreeL2 d)),
          IsUnit (1 - (q⁻¹ : ℂ) • (w * Z * w)) ∧
            ‖Ring.inverse F * relativeResolvent ((q⁻¹ : ℂ) • (w * Z * w)) *
              Ring.inverse F‖ ≤ K * u⁻¹) :
    ‖originalCutoffTraceLogDifference hf hL hfinite ε ha ht w Λ‖ ≤
      2 * Λ₀⁻¹ * cutoffTraceUniformConstant ε ha C D Q R K Λ₀ *
        cutoffTraceSpatialWeight L * cutoffTraceParameterWeight M u *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite := by
  let T := originalCutoffBaseTraceOperator Ω hfinite ε ha ht w
  let U := originalCutoffDisplacementTraceOperator hf hL hfinite ε ha ht w
  let Y := originalCutoffOrdinaryTraceOperator hf hL hfinite ε ha ht w
  let F := (originalAnalyticWeightSymbol (d := d) ε ((d : ℝ) / 2) t).operator volume
  let G := 1 + v.symbol.operator volume
  let S := cutoffTraceUniformConstant ε ha C D Q R K Λ₀ *
    cutoffTraceSpatialWeight L * cutoffTraceParameterWeight M u *
      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hΛpos := hΛ₀.trans_le hΛ
  have hi : Λ⁻¹ ≤ Λ₀⁻¹ := inv_anti₀ hΛ₀ hΛ
  have hα : ‖(Λ⁻¹ : ℂ)‖ ≤ Λ₀⁻¹ := by
    simpa only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛpos] using hi
  have h₁ (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (q : ℝ) (hq : 0 < q) :
      IsUnit (1 - (q⁻¹ : ℂ) • (T + (θ : ℂ) • U).operator) ∧
        ‖Ring.inverse F * relativeResolvent ((q⁻¹ : ℂ) •
          (T + (θ : ℂ) • U).operator) * Ring.inverse F‖ ≤ K * u⁻¹ := by
    rw [(originalCutoffTraceOperator_segments hf hL hfinite ε ha ht w θ).1]
    exact hpaths θ hθ q hq _ (by simp)
  have h₂ (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (q : ℝ) (hq : 0 < q) :
      IsUnit (1 - (q⁻¹ : ℂ) • (T + U + (θ : ℂ) • Y).operator) ∧
        ‖Ring.inverse F * relativeResolvent ((q⁻¹ : ℂ) •
          (T + U + (θ : ℂ) • Y).operator) * Ring.inverse F‖ ≤ K * u⁻¹ := by
    rw [(originalCutoffTraceOperator_segments hf hL hfinite ε ha ht w θ).2.1]
    exact hpaths θ hθ q hq _ (by simp)
  have hbase := h₁ 0 (by norm_num) Λ hΛpos
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hbase
  rcases hproducts with ⟨hU, hUz, hA, hAb, hY, hYb, hlin, hLb⟩
  have hG : G - 1 = v.symbol.operator volume := by dsimp only [G]; abel
  have hb₁ (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1) :
      ‖TraceOperator.spectralAffineTraceKernel T U Λ θ‖ ≤ S := by
    have hcθ : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    have hβ : ‖(θ : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcθ.1] using hcθ.2
    have hh := weightedResolvent_first_segment_parameter_bound T.operator G
      (positionProjection Ω) U.operator F (Λ⁻¹ : ℂ) (θ : ℂ)
      (h₁ θ hcθ Λ hΛpos).1 hbase.1 hF hU hUz
      (by simpa only [hG, U, originalCutoffDisplacementTraceOperator] using hlin)
      (by simpa only [hG, T, F, originalCutoffBaseTraceOperator] using hcorrection.1) hA
      hM hu hu1 hB (sourceColumnWordRate_pos ε).le (inv_nonneg.mpr hΛ₀.le) hK
      (by positivity : 0 ≤ Real.sqrt L * C ^ 2 * Q)
      (by positivity : 0 ≤ Λ₀⁻¹ * R)
      (by positivity : 0 ≤ Real.sqrt L * C ^ 2 * D * Q)
      n hα hβ (h₁ θ hcθ Λ hΛpos).2 hbase.2 hAb
      (by simpa only [hG, T, F, originalCutoffBaseTraceOperator] using hcorrection.2)
      (by simpa only [hG, U, originalCutoffDisplacementTraceOperator] using hLb)
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (cutoffTrace_first_coefficient_le ε ha hL hD hQ hR hK hΛ₀)
        (cutoffTraceParameterWeight_nonneg M u hu)) (Real.exp_pos _).le) hB
  have hb₂ (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1) :
      ‖TraceOperator.spectralAffineTraceKernel (T + U) Y Λ θ‖ ≤ S := by
    have hcθ : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    have hcoef := cutoffOrdinaryCoefficient_nonneg hL
    have hh := weightedResolvent_second_segment_parameter_bound
      (relativeResolvent ((Λ⁻¹ : ℂ) • (T + U + (θ : ℂ) • Y).operator)) Y.operator F
      hF hY hM hu hu1 hB hK
      (by positivity : 0 ≤ cutoffOrdinaryCoefficient L *
        (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * Q)
      n (h₂ θ hcθ Λ hΛpos).2 hYb
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (cutoffTrace_second_coefficient_le ε ha hL hD hQ hR hK hΛ₀)
        (cutoffTraceParameterWeight_nonneg M u hu)) (Real.exp_pos _).le) hB
  have hh := TraceOperator.trace_spectralLog_two_segments_norm_le T U Y hΛpos
    (fun θ hθ q hq => (h₁ θ hθ q hq).1) (fun θ hθ q hq => (h₂ θ hθ q hq).1)
    hb₁ hb₂
  apply hh.trans
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (cutoffTraceUniformConstant_nonneg ε ha hD hQ hR hK hΛ₀)
        (cutoffTraceSpatialWeight_nonneg hL))
      (cutoffTraceParameterWeight_nonneg M u hu)) (Real.exp_pos _).le) hB
  calc
    _ ≤ Λ₀⁻¹ * (S + S) := mul_le_mul_of_nonneg_right hi (add_nonneg hS hS)
    _ = _ := by dsimp only [S]; ring

end HighDimensionalNeumannPolya
