module

public import HighDimensionalNeumannPolya.LocalizedCommutatorHeat

/-!
Actual two-factor products for the first three inside linear terms.
The localization remains on the left of the multiplier commutator,
and outside root factors remain on its right.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

theorem projection_inside_product {A : Type*} [Ring A]
    (P F b c R : A) (hP : P * P = P) :
    P * F * P * b * (c * P - P * c) * P * R =
      (P * F * P * b * (1 - P)) * ((1 - P) * c * P * R) := by
  have hPP (X : A) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  noncomm_ring
  simp only [hPP]
  abel

theorem projection_inside_factorization {A : Type*} [Ring A]
    (P F b c R : A) (hP : P * P = P) :
    (P * F * P * b * (1 - P)) * ((1 - P) * c * P * R) =
      -(P * (F * (b * P - P * b)) * (1 - P)) *
        ((1 - P) * ((c * P - P * c) * R)) := by
  have hPP (X : A) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  noncomm_ring
  simp only [hPP]
  abel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def insideLinearProduct (P F b c R : H →L[ℂ] H) : H →L[ℂ] H :=
  (P * F * P * b * (1 - P)) * ((1 - P) * c * P * R)

theorem insideLinearProduct_isTraceClass
    {P F b c R : H →L[ℂ] H} (hP : P * P = P)
    (hL : IsHilbertSchmidt (F * (b * P - P * b)))
    (hR : IsHilbertSchmidt ((c * P - P * c) * R)) :
    IsTraceClass (insideLinearProduct P F b c R) := by
  rw [insideLinearProduct, projection_inside_factorization P F b c R hP]
  exact hilbertSchmidt_mul_isTraceClass
    ((hL.comp_left P).comp_right (1 - P)).neg (hR.comp_left (1 - P))

theorem insideLinearProduct_traceNorm_le
    {P F b c R : H →L[ℂ] H} (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) (hnQ : ‖1 - P‖ ≤ 1)
    (hL : IsHilbertSchmidt (F * (b * P - P * b)))
    (hR : IsHilbertSchmidt ((c * P - P * c) * R)) :
    traceNorm (insideLinearProduct P F b c R) ≤
      hilbertSchmidtNorm (F * (b * P - P * b)) *
        hilbertSchmidtNorm ((c * P - P * c) * R) := by
  let A := P * (F * (b * P - P * b)) * (1 - P)
  let B := (1 - P) * ((c * P - P * c) * R)
  have hA : IsHilbertSchmidt A := (hL.comp_left P).comp_right (1 - P)
  have hB : IsHilbertSchmidt B := hR.comp_left (1 - P)
  have he : insideLinearProduct P F b c R = -(A * B) := by
    rw [insideLinearProduct, projection_inside_factorization P F b c R hP, neg_mul]
  rw [he]
  let T : TraceOperator H H := ⟨A * B, hilbertSchmidt_mul_isTraceClass hA hB⟩
  change ‖-T‖ ≤ _
  rw [norm_neg]
  apply (traceNorm_hilbertSchmidt_mul_le hA hB).trans
  apply mul_le_mul _ (hilbertSchmidtNorm_mul_contraction_left hR hnQ)
    (hilbertSchmidtNorm_nonneg B)
    (hilbertSchmidtNorm_nonneg (F * (b * P - P * b)))
  exact (hilbertSchmidtNorm_mul_contraction_right (hL.comp_left P) hnQ).trans
    (hilbertSchmidtNorm_mul_contraction_left hL hnP)

theorem insideLinearProduct_trace_norm_le
    {P F b c R : H →L[ℂ] H} (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) (hnQ : ‖1 - P‖ ≤ 1)
    (hL : IsHilbertSchmidt (F * (b * P - P * b)))
    (hR : IsHilbertSchmidt ((c * P - P * c) * R)) :
    ‖operatorTrace (insideLinearProduct P F b c R)‖ ≤
      hilbertSchmidtNorm (F * (b * P - P * b)) *
        hilbertSchmidtNorm ((c * P - P * c) * R) :=
  (norm_operatorTrace_le_traceNorm (insideLinearProduct_isTraceClass hP hL hR)).trans
    (insideLinearProduct_traceNorm_le hP hnP hnQ hL hR)

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem norm_positionComplement_le (Ω : Opens (Point d)) :
    ‖positionComplement Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (by simpa only [one_mul] using norm_positionComplement_apply_le Ω)

theorem insideLinearProduct_trace_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (F b c R : FreeL2 d →L[ℂ] FreeL2 d)
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hleft : hilbertSchmidtSq (F * (b * positionProjection Ω - positionProjection Ω * b)) ≤
      ENNReal.ofReal (L ^ 2 * relativeHeatMass Ω hfinite))
    (hright : hilbertSchmidtSq ((c * positionProjection Ω - positionProjection Ω * c) * R) ≤
      ENNReal.ofReal (K ^ 2 * relativeHeatMass Ω hfinite)) :
    IsTraceClass (insideLinearProduct (positionProjection Ω) F b c R) ∧
    ‖operatorTrace (insideLinearProduct (positionProjection Ω) F b c R)‖ ≤
      L * K * relativeHeatMass Ω hfinite := by
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hleft' := hleft.trans_lt ENNReal.ofReal_lt_top
  have hright' := hright.trans_lt ENNReal.ofReal_lt_top
  refine ⟨insideLinearProduct_isTraceClass (positionProjection_idempotent Ω) hleft' hright', ?_⟩
  apply (insideLinearProduct_trace_norm_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω) hleft' hright').trans
  have hl := hilbertSchmidtNorm_le_scale_sqrt hL
    (hilbertSchmidtNorm_sq_le_of_bound (by positivity) hleft)
  have hr := hilbertSchmidtNorm_le_scale_sqrt hK
    (hilbertSchmidtNorm_sq_le_of_bound (by positivity) hright)
  calc
    _ ≤ (L * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (K * Real.sqrt (relativeHeatMass Ω hfinite)) :=
      mul_le_mul hl hr (hilbertSchmidtNorm_nonneg _) (by positivity)
    _ = _ := by ring_nf; rw [Real.sq_sqrt hB]; ring

theorem insideLinearProduct_trace_heat_of_sq_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (F b c R : FreeL2 d →L[ℂ] FreeL2 d)
    {A B L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hleft : hilbertSchmidtSq (F * (b * positionProjection Ω - positionProjection Ω * b)) ≤
      ENNReal.ofReal (L ^ 2 * A * relativeHeatMass Ω hfinite))
    (hright : hilbertSchmidtSq ((c * positionProjection Ω - positionProjection Ω * c) * R) ≤
      ENNReal.ofReal (B * relativeHeatMass Ω hfinite)) :
    IsTraceClass (insideLinearProduct (positionProjection Ω) F b c R) ∧
    ‖operatorTrace (insideLinearProduct (positionProjection Ω) F b c R)‖ ≤
      L * Real.sqrt A * Real.sqrt B * relativeHeatMass Ω hfinite := by
  apply insideLinearProduct_trace_heat_le Ω hfinite hpos hd F b c R
    (mul_nonneg hL (Real.sqrt_nonneg A)) (Real.sqrt_nonneg B)
  · rwa [mul_pow, Real.sq_sqrt hA]
  · rwa [Real.sq_sqrt hB]

end HighDimensionalNeumannPolya
