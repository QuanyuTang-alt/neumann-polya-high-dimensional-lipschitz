module

public import HighDimensionalNeumannPolya.InsideDoubleHeat

/-!
Continuity of the actual inside two-factor products.  The bounded test
multiplier is fixed, and both Hilbert--Schmidt factors may vary.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem operatorTrace_neg_of_isTraceClass {A : H →L[ℂ] H}
    (hA : IsTraceClass A) : operatorTrace (-A) = -operatorTrace A := by
  let T : TraceOperator H H := ⟨A, hA⟩
  change TraceOperator.trace (-T) = -TraceOperator.trace T
  exact map_neg _ _

theorem hilbertSchmidt_product_trace_difference_le {A A' B B' : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hA' : IsHilbertSchmidt A')
    (hB : IsHilbertSchmidt B) (hB' : IsHilbertSchmidt B') :
    ‖operatorTrace (A' * B') - operatorTrace (A * B)‖ ≤
      hilbertSchmidtNorm (A' - A) * hilbertSchmidtNorm B' +
        hilbertSchmidtNorm A * hilbertSchmidtNorm (B' - B) := by
  have h₁ := hilbertSchmidt_mul_isTraceClass (hA'.sub hA) hB'
  have h₂ := hilbertSchmidt_mul_isTraceClass hA (hB'.sub hB)
  have he : A' * B' = A * B + ((A' - A) * B' + A * (B' - B)) := by
    noncomm_ring
  rw [he, operatorTrace_add (hilbertSchmidt_mul_isTraceClass hA hB) (h₁.add h₂),
    add_sub_cancel_left, operatorTrace_add h₁ h₂]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_operatorTrace_le_traceNorm h₁).trans
      (traceNorm_hilbertSchmidt_mul_le (hA'.sub hA) hB'))
    ((norm_operatorTrace_le_traceNorm h₂).trans
      (traceNorm_hilbertSchmidt_mul_le hA (hB'.sub hB))))

theorem insideLinearProduct_trace_difference_norm_le
    {P F b b' c c' R R' : H →L[ℂ] H}
    (hP : P * P = P) (hnP : ‖P‖ ≤ 1) (hnQ : ‖1 - P‖ ≤ 1)
    (hA : IsHilbertSchmidt (b * P - P * b))
    (hA' : IsHilbertSchmidt (b' * P - P * b'))
    (hB : IsHilbertSchmidt ((c * P - P * c) * R))
    (hB' : IsHilbertSchmidt ((c' * P - P * c') * R')) :
    ‖operatorTrace (insideLinearProduct P F b' c' R') -
      operatorTrace (insideLinearProduct P F b c R)‖ ≤
      ‖F‖ * (hilbertSchmidtNorm ((b' * P - P * b') - (b * P - P * b)) *
          hilbertSchmidtNorm ((c' * P - P * c') * R') +
        hilbertSchmidtNorm (b * P - P * b) *
          hilbertSchmidtNorm (((c' * P - P * c') * R') -
            ((c * P - P * c) * R))) := by
  let A := P * (F * (b * P - P * b)) * (1 - P)
  let A' := P * (F * (b' * P - P * b')) * (1 - P)
  let B := (1 - P) * ((c * P - P * c) * R)
  let B' := (1 - P) * ((c' * P - P * c') * R')
  have hL : IsHilbertSchmidt A := ((hA.comp_left F).comp_left P).comp_right (1 - P)
  have hL' : IsHilbertSchmidt A' := ((hA'.comp_left F).comp_left P).comp_right (1 - P)
  have hR : IsHilbertSchmidt B := hB.comp_left (1 - P)
  have hR' : IsHilbertSchmidt B' := hB'.comp_left (1 - P)
  have he : insideLinearProduct P F b c R = -(A * B) := by
    rw [insideLinearProduct, projection_inside_factorization P F b c R hP, neg_mul]
  have he' : insideLinearProduct P F b' c' R' = -(A' * B') := by
    rw [insideLinearProduct, projection_inside_factorization P F b' c' R' hP, neg_mul]
  rw [he', he, operatorTrace_neg_of_isTraceClass (hilbertSchmidt_mul_isTraceClass hL' hR'),
    operatorTrace_neg_of_isTraceClass (hilbertSchmidt_mul_isTraceClass hL hR),
    show -operatorTrace (A' * B') - -operatorTrace (A * B) =
      -(operatorTrace (A' * B') - operatorTrace (A * B)) by abel, norm_neg]
  apply (hilbertSchmidt_product_trace_difference_le hL hL' hR hR').trans
  have hleft (X : H →L[ℂ] H) (hX : IsHilbertSchmidt X) :
      hilbertSchmidtNorm (P * (F * X) * (1 - P)) ≤ ‖F‖ * hilbertSchmidtNorm X :=
    (hilbertSchmidtNorm_mul_contraction_right ((hX.comp_left F).comp_left P) hnQ).trans
      ((hilbertSchmidtNorm_mul_contraction_left (hX.comp_left F) hnP).trans
        (hilbertSchmidtNorm_comp_left_le hX F))
  have hΔA : A' - A =
      P * (F * ((b' * P - P * b') - (b * P - P * b))) * (1 - P) := by
    dsimp only [A, A']
    noncomm_ring
  have hΔB : B' - B =
      (1 - P) * (((c' * P - P * c') * R') - ((c * P - P * c) * R)) := by
    dsimp only [B, B']
    noncomm_ring
  have hl := hleft _ hA
  have hlΔ := hleft _ (hA'.sub hA)
  rw [← hΔA] at hlΔ
  have hr := hilbertSchmidtNorm_mul_contraction_left hB' hnQ
  have hrΔ := hilbertSchmidtNorm_mul_contraction_left (hB'.sub hB) hnQ
  rw [← hΔB] at hrΔ
  exact (add_le_add
    (mul_le_mul hlΔ hr (hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (norm_nonneg F) (hilbertSchmidtNorm_nonneg _)))
    (mul_le_mul hl hrΔ (hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (norm_nonneg F) (hilbertSchmidtNorm_nonneg _)))).trans_eq
      (by ring)

theorem insideLinearProduct_trace_difference_heat_le
    {P F b b' c c' R R' : H →L[ℂ] H} {K A B s V : ℝ}
    (hP : P * P = P) (hnP : ‖P‖ ≤ 1) (hnQ : ‖1 - P‖ ≤ 1)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s) (hV : 0 ≤ V)
    (hF : ‖F‖ ≤ K)
    (h₁ : hilbertSchmidtSq (b * P - P * b) ≤ ENNReal.ofReal (A * V))
    (h₁' : IsHilbertSchmidt (b' * P - P * b'))
    (h₂ : IsHilbertSchmidt ((c * P - P * c) * R))
    (h₂' : hilbertSchmidtSq ((c' * P - P * c') * R') ≤ ENNReal.ofReal (B * V))
    (hΔ₁ : hilbertSchmidtSq ((b' * P - P * b') - (b * P - P * b)) ≤
      ENNReal.ofReal (s ^ 2 * V))
    (hΔ₂ : hilbertSchmidtSq (((c' * P - P * c') * R') -
      ((c * P - P * c) * R)) ≤ ENNReal.ofReal (s ^ 2 * V)) :
    ‖operatorTrace (insideLinearProduct P F b' c' R') -
      operatorTrace (insideLinearProduct P F b c R)‖ ≤
      K * (Real.sqrt A + Real.sqrt B) * s * V := by
  have h₁hs := h₁.trans_lt ENNReal.ofReal_lt_top
  have h₂hs := h₂'.trans_lt ENNReal.ofReal_lt_top
  apply (insideLinearProduct_trace_difference_norm_le hP hnP hnQ h₁hs h₁' h₂ h₂hs).trans
  have hn₁ := hilbertSchmidtNorm_le_sqrt_product hA
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hA hV) h₁)
  have hn₂ := hilbertSchmidtNorm_le_sqrt_product hB
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hB hV) h₂')
  have hnΔ₁ := hilbertSchmidtNorm_le_scale_sqrt hs
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg s) hV) hΔ₁)
  have hnΔ₂ := hilbertSchmidtNorm_le_scale_sqrt hs
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg s) hV) hΔ₂)
  calc
    _ ≤ K * ((s * Real.sqrt V) * (Real.sqrt B * Real.sqrt V) +
        (Real.sqrt A * Real.sqrt V) * (s * Real.sqrt V)) :=
      mul_le_mul hF (add_le_add
        (mul_le_mul hnΔ₁ hn₂ (hilbertSchmidtNorm_nonneg _) (by positivity))
        (mul_le_mul hn₁ hnΔ₂ (hilbertSchmidtNorm_nonneg _) (by positivity)))
        (add_nonneg (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
          (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))) hK
    _ = _ := by ring_nf; rw [Real.sq_sqrt hV]; ring

end HighDimensionalNeumannPolya
