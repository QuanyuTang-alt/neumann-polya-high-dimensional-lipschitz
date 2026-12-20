module

public import HighDimensionalNeumannPolya.DiagonalCutoffTraceLog
public import HighDimensionalNeumannPolya.DiagonalCutoffParameterProducts
public import HighDimensionalNeumannPolya.OriginalCutoffTraceAssembly

/-!
Both trace paths of the actual diagonal cutoff sum are bounded with
one scalar source and one quantum resolvent. The constants `Q` and `R`
may contain the linear cardinality factors from the source estimates;
the resulting constant is polynomial in those factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem cutoffTraceUniformConstant_cardinality_le
    (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) {C D Q R K Λ₀ h : ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hΛ₀ : 0 < Λ₀) (hh : 0 ≤ h) :
    cutoffTraceUniformConstant ε ha C D (h * Q) (h * R) K Λ₀ ≤
      (1 + h) ^ 2 * cutoffTraceUniformConstant ε ha C D Q R K Λ₀ := by
  let A := C ^ 2 * D * Q + K * (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * Q
  let B := Λ₀⁻¹ * R * C ^ 2 * Q + Λ₀⁻¹ * K ^ 2 * (C ^ 2 * Q) ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hh₁ : h ≤ (1 + h) ^ 2 := by nlinarith only [hh, sq_nonneg h]
  have hh₂ : h ^ 2 ≤ (1 + h) ^ 2 := by nlinarith only [hh]
  calc
    _ = h * A + h ^ 2 * B := by
      unfold cutoffTraceUniformConstant
      dsimp only [A, B]
      ring
    _ ≤ (1 + h) ^ 2 * A + (1 + h) ^ 2 * B :=
      add_le_add (mul_le_mul_of_nonneg_right hh₁ hA) (mul_le_mul_of_nonneg_right hh₂ hB)
    _ = _ := by unfold cutoffTraceUniformConstant; dsimp only [A, B]; ring

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L : ℝ} {f : Point d → ℝ}

set_option maxHeartbeats 1000000 in
theorem diagonalCutoffTraceLogDifference_parameter_bound
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f)
    (hL : 0 ≤ L) (ε : ℝ≥0) {a t Λ Λ₀ M u C D Q R K : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1)
    (_hC : 0 ≤ C) (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hB : 0 ≤ relativeHeatMass Ω hfinite) (n : ℕ)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (w : FreeL2 d →L[ℂ] FreeL2 d) (z : SupportedComplexSourceFactor ε t d)
    (hF : IsUnit ((originalAnalyticWeightSymbol (d := d) ε ((d : ℝ) / 2) t).operator volume))
    (hproducts :
      let V := fun m => (v m).operator volume
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      let U := w * finiteDiagonalConjugation s V (originalCutoffDisplacementChange hf ε ha ht) * w
      let Y := w * finiteDiagonalConjugation s V (originalCutoffOrdinaryChange hf hL ε ha ht) * w
      let e := Real.exp (-sourceColumnWordRate ε * (n : ℝ))
      IsTraceClass U ∧ operatorTrace U = 0 ∧ IsHilbertSchmidt (F * U * F) ∧
        hilbertSchmidtNorm (F * U * F) ≤ Real.sqrt L * C ^ 2 * Q *
          (1 + M) ^ 2 * e * Real.sqrt (relativeHeatMass Ω hfinite) ∧
        IsTraceClass (F * Y * F) ∧ traceNorm (F * Y * F) ≤
          cutoffOrdinaryCoefficient L * (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 *
            Q * (1 + M) ^ 4 * e * relativeHeatMass Ω hfinite ∧
        IsTraceClass (positionProjection Ω * z.symbol.operator volume * U) ∧
        ‖operatorTrace (positionProjection Ω * z.symbol.operator volume * U)‖ ≤
          Real.sqrt L * C ^ 2 * D * Q * (1 + M) ^ 4 * u⁻¹ ^ 2 *
            e * relativeHeatMass Ω hfinite)
    (hcorrection :
      let V := fun m => (v m).operator volume
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      let T := w * finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha ht) * w
      let E := Ring.inverse F * (relativeResolvent ((Λ⁻¹ : ℂ) • T) -
        1 - positionProjection Ω * z.symbol.operator volume) * Ring.inverse F
      IsHilbertSchmidt E ∧ hilbertSchmidtNorm E ≤
        (Λ₀⁻¹ * R) * (1 + M) ^ 10 * u⁻¹ ^ 11 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
            Real.sqrt (relativeHeatMass Ω hfinite))
    (hpaths :
      let V := fun m => (v m).operator volume
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ q : ℝ, 0 < q →
        ∀ Z ∈ ({originalCutoffFirstSegment hf ε ha ht θ,
          originalCutoffSecondSegment hf hL ε ha ht θ} : Set (FreeL2 d →L[ℂ] FreeL2 d)),
          IsUnit (1 - (q⁻¹ : ℂ) • (w * finiteDiagonalConjugation s V Z * w)) ∧
            ‖Ring.inverse F * relativeResolvent ((q⁻¹ : ℂ) •
              (w * finiteDiagonalConjugation s V Z * w)) * Ring.inverse F‖ ≤ K * u⁻¹) :
    ‖diagonalCutoffTraceLogDifference hf hL hfinite ε ha ht s v w Λ‖ ≤
      2 * Λ₀⁻¹ * cutoffTraceUniformConstant ε ha C D Q R K Λ₀ *
        cutoffTraceSpatialWeight L * cutoffTraceParameterWeight M u *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite := by
  let T := diagonalCutoffBaseTraceOperator Ω hfinite ε ha ht s v w
  let U := diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha ht s v w
  let Y := diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha ht s v w
  let F := (originalAnalyticWeightSymbol (d := d) ε ((d : ℝ) / 2) t).operator volume
  let G := 1 + z.symbol.operator volume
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
    rw [(diagonalCutoffTraceOperator_segments hf hL hfinite ε ha ht s v w θ).1]
    exact hpaths θ hθ q hq _ (by simp)
  have h₂ (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (q : ℝ) (hq : 0 < q) :
      IsUnit (1 - (q⁻¹ : ℂ) • (T + U + (θ : ℂ) • Y).operator) ∧
        ‖Ring.inverse F * relativeResolvent ((q⁻¹ : ℂ) •
          (T + U + (θ : ℂ) • Y).operator) * Ring.inverse F‖ ≤ K * u⁻¹ := by
    rw [(diagonalCutoffTraceOperator_segments hf hL hfinite ε ha ht s v w θ).2.1]
    exact hpaths θ hθ q hq _ (by simp)
  have hbase := h₁ 0 (by norm_num) Λ hΛpos
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hbase
  rcases hproducts with ⟨hU, hUz, hA, hAb, hY, hYb, hlin, hLb⟩
  have hG : G - 1 = z.symbol.operator volume := by dsimp only [G]; abel
  have hb₁ (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1) :
      ‖TraceOperator.spectralAffineTraceKernel T U Λ θ‖ ≤ S := by
    have hcθ : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    have hβ : ‖(θ : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcθ.1] using hcθ.2
    have hh := weightedResolvent_first_segment_parameter_bound T.operator G
      (positionProjection Ω) U.operator F (Λ⁻¹ : ℂ) (θ : ℂ)
      (h₁ θ hcθ Λ hΛpos).1 hbase.1 hF hU hUz
      (by simpa only [hG, U, diagonalCutoffDisplacementTraceOperator] using hlin)
      (by simpa only [hG, T, F, diagonalCutoffBaseTraceOperator] using hcorrection.1) hA
      hM hu hu1 hB (sourceColumnWordRate_pos ε).le (inv_nonneg.mpr hΛ₀.le) hK
      (by positivity : 0 ≤ Real.sqrt L * C ^ 2 * Q)
      (by positivity : 0 ≤ Λ₀⁻¹ * R)
      (by positivity : 0 ≤ Real.sqrt L * C ^ 2 * D * Q)
      n hα hβ (h₁ θ hcθ Λ hΛpos).2 hbase.2 hAb
      (by simpa only [hG, T, F, diagonalCutoffBaseTraceOperator] using hcorrection.2)
      (by simpa only [hG, U, diagonalCutoffDisplacementTraceOperator] using hLb)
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
