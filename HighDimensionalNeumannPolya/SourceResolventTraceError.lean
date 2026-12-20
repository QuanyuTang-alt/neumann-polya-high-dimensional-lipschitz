module

public import HighDimensionalNeumannPolya.SignedSourceFiniteEstimates
public import HighDimensionalNeumannPolya.WeightedResolventTraceError
public import HighDimensionalNeumannPolya.SourceSupportedScalarTrace

/-!
The complete source finite-product estimates give an actual relative
resolvent trace error and its classical scalar integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem four_nonneg_products_le_two_square (a : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i) {S : ℝ} (hs : (∑ i, a i) ≤ S) :
    a 1 * a 0 + a 3 * a 2 ≤ 2 * S ^ 2 := by
  have hi (i : Fin 4) : a i ≤ S :=
    (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i)).trans hs
  have hS : 0 ≤ S := (ha 0).trans (hi 0)
  have h10 := mul_le_mul (hi 1) (hi 0) (ha 0) hS
  have h32 := mul_le_mul (hi 3) (hi 2) (ha 2) hS
  nlinarith only [h10, h32]

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem sourceFiniteProductEstimates_resolvent_trace_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h f v : SupportedComplexSourceFactor ε t d) {B K : ℝ}
    (hK : 0 ≤ K) (hmass : 0 ≤ relativeHeatMass Ω hfinite)
    (he : SourceFiniteProductEstimates Ω hfinite hτ a x h f v B) (α : ℂ)
    (hTunit : IsUnit (1 - α • sourceThreeWeightNumerator Ω hτ a x h))
    (hνunit : IsUnit (1 - α • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)))
    (hG : relativeResolvent (α • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)) = 1 + v.symbol.operator volume)
    (hF : IsUnit (1 + f.symbol.operator volume))
    (hweighted : ‖Ring.inverse (1 + f.symbol.operator volume) *
      relativeResolvent (α • sourceThreeWeightNumerator Ω hτ a x h) *
        Ring.inverse (1 + f.symbol.operator volume)‖ ≤ K) :
    let R := relativeResolvent (α • sourceThreeWeightNumerator Ω hτ a x h)
    let P := positionProjection Ω
    IsTraceClass (R - 1 - P * v.symbol.operator volume * P) ∧
      operatorTrace (R - 1 - P * v.symbol.operator volume * P) =
        operatorTrace (R - 1) - (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, v.factor.value (physicalMomentum ξ) ∧
      ‖operatorTrace (R - 1 - P * v.symbol.operator volume * P)‖ ≤
        (‖α‖ * B + 2 * ‖α‖ ^ 2 * K * B ^ 2) * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let Q := positionComplement Ω
  let T := sourceThreeWeightNumerator Ω hτ a x h
  let ν := threeWeightReference (a.symbol.operator volume)
    (x.symbol.operator volume) (h.symbol.operator volume)
  let F := 1 + f.symbol.operator volume
  let G := relativeResolvent (α • ν)
  let R := relativeResolvent (α • T)
  let Y := T * P - P * ν
  let Yflat := P * T - ν * P
  change G = 1 + v.symbol.operator volume at hG
  have hHS : sourceFiniteHSProducts Ω hτ a x h f v =
      ![F * Y * G, G * Yflat * F, F * T * Q, Q * T * F] := by
    unfold sourceFiniteHSProducts
    rw [← hG]
  have hTS : sourceFiniteTraceProducts Ω hτ a x h v =
      ![G * P * Y * G * P, Q * T * Q] := by
    unfold sourceFiniteTraceProducts
    rw [← hG]
  have hGsub : G - 1 = v.symbol.operator volume := by
    rw [hG, add_sub_cancel_left]
  have hscalar := source_supported_scalar_trace Ω hfinite v
  have hscalarG : IsTraceClass (P * (G - 1) * P) := by
    rw [hGsub]
    exact hscalar.1
  have h₁ : IsHilbertSchmidt (F * Y * G) := by
    simpa only [hHS, Matrix.cons_val] using he.hilbertSchmidt 0
  have h₂ : IsHilbertSchmidt (G * Yflat * F) := by
    simpa only [hHS, Matrix.cons_val] using
      he.hilbertSchmidt 1
  have h₃ : IsHilbertSchmidt (F * T * Q) := by
    simpa only [hHS, Matrix.cons_val] using
      he.hilbertSchmidt 2
  have h₄ : IsHilbertSchmidt (Q * T * F) := by
    simpa only [hHS, Matrix.cons_val] using
      he.hilbertSchmidt 3
  have hlin : IsTraceClass (G * P * Y * G * P) := by
    simpa only [hTS, Matrix.cons_val] using he.traceClass 0
  have hcomp : IsTraceClass (Q * T * Q) := by
    simpa only [hTS, Matrix.cons_val] using
      he.traceClass 1
  have hTC := sourceThreeWeightNumerator_isTraceClass Ω hfinite hτ a x h
  obtain ⟨hD, hDb⟩ := relativeResolvent_weighted_trace_error T ν P F α hTC hTunit hνunit
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hF hscalarG
    h₁ h₂ h₃ h₄ hlin hcomp
  have hsum : ‖operatorTrace (G * P * Y * G * P)‖ + ‖operatorTrace (Q * T * Q)‖ ≤
      B * relativeHeatMass Ω hfinite := by
    simpa only [Fin.sum_univ_two, hTS, Matrix.cons_val] using he.trace_sum
  have hprod := four_nonneg_products_le_two_square
    (fun i => hilbertSchmidtNorm (sourceFiniteHSProducts Ω hτ a x h f v i))
    (fun i => hilbertSchmidtNorm_nonneg _) he.hilbertSchmidt_sum
  simp only [hHS, Matrix.cons_val] at hprod
  change hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * Y * G) +
    hilbertSchmidtNorm (Q * T * F) * hilbertSchmidtNorm (F * T * Q) ≤
      2 * (B * Real.sqrt (relativeHeatMass Ω hfinite)) ^ 2 at hprod
  have hsquare : (B * Real.sqrt (relativeHeatMass Ω hfinite)) ^ 2 =
      B ^ 2 * relativeHeatMass Ω hfinite := by
    rw [mul_pow, Real.sq_sqrt hmass]
  rw [hsquare] at hprod
  have hprod0 : 0 ≤ hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * Y * G) +
      hilbertSchmidtNorm (Q * T * F) * hilbertSchmidtNorm (F * T * Q) :=
    add_nonneg (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
      (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
  have hD' : IsTraceClass (R - 1 - P * v.symbol.operator volume * P) := by
    change IsTraceClass (R - 1 - P * (G - 1) * P) at hD
    rwa [hGsub] at hD
  refine ⟨hD', ?_, ?_⟩
  · rw [operatorTrace_sub_traceClass (relativeResolvent_sub_one_isTraceClass
      (hTC.smul α) hTunit) hscalar.1, hscalar.2]
  · apply (show ‖operatorTrace (R - 1 - P * v.symbol.operator volume * P)‖ ≤
      ‖α‖ * (‖operatorTrace (G * P * Y * G * P)‖ + ‖operatorTrace (Q * T * Q)‖) +
        ‖α‖ ^ 2 * ‖Ring.inverse F * R * Ring.inverse F‖ *
          (hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * Y * G) +
            hilbertSchmidtNorm (Q * T * F) * hilbertSchmidtNorm (F * T * Q)) by
      change ‖operatorTrace (R - 1 - P * (G - 1) * P)‖ ≤
        ‖α‖ * (‖operatorTrace (G * P * Y * G * P)‖ + ‖operatorTrace (Q * T * Q)‖) +
          ‖α‖ ^ 2 * ‖Ring.inverse F * R * Ring.inverse F‖ *
            (hilbertSchmidtNorm (G * Yflat * F) * hilbertSchmidtNorm (F * Y * G) +
              hilbertSchmidtNorm (Q * T * F) * hilbertSchmidtNorm (F * T * Q)) at hDb
      rwa [hGsub] at hDb).trans
    calc
      _ ≤ ‖α‖ * (B * relativeHeatMass Ω hfinite) +
          (‖α‖ ^ 2 * K) * (2 * (B ^ 2 * relativeHeatMass Ω hfinite)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
          (mul_le_mul (mul_le_mul_of_nonneg_left hweighted (sq_nonneg ‖α‖))
            hprod hprod0 (mul_nonneg (sq_nonneg ‖α‖) hK))
      _ = _ := by ring

end HighDimensionalNeumannPolya
