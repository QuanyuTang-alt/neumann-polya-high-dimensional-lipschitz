module

public import HighDimensionalNeumannPolya.ProjectionCornerTrace
public import HighDimensionalNeumannPolya.ProjectionIntertwiner

/-!
Relative smooth traces for a localized free generator. The linear term
is the literal compressed cyclic term; the remaining error is quadratic
in the relative and off-diagonal Hilbert--Schmidt defects.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem operatorTrace_sub_traceClass {X Y : H →L[ℂ] H}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    operatorTrace (X - Y) = operatorTrace X - operatorTrace Y := by
  let T : TraceOperator H H := ⟨X, hX⟩
  let U : TraceOperator H H := ⟨Y, hY⟩
  exact (TraceOperator.trace (H := H)).map_sub T U

theorem smoothCfc_hilbertSchmidt_isTraceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hAhs : IsHilbertSchmidt A) :
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) := by
  have hzero : IsHilbertSchmidt ((0 : H →L[ℂ] H) * 1) := by
    rw [zero_mul]
    exact isHilbertSchmidt_zero
  have h := smoothTest_compressed_difference_isTraceClass hf hcomp hf₀ hf'
    (IsSelfAdjoint.zero _) hA (IsSelfAdjoint.one _) hzero hAhs
  simpa only [zero_add, cfc_apply_zero, Complex.zero_re, hf₀, map_zero, sub_zero,
    one_mul, mul_one] using h

omit [SeparableSpace H] in
theorem smoothCfc_localized_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {A P : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hAP : IsHilbertSchmidt (A * P)) :
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A * P) := by
  have h := smoothCfc_intertwiner_control hf hcomp hf₀ hA (IsSelfAdjoint.zero _) P
    (by simpa only [mul_zero, sub_zero] using hAP)
  simpa only [cfc_apply_zero, Complex.zero_re, hf₀, map_zero, mul_zero, sub_zero] using h.1

theorem smoothCfc_projection_isTraceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {P b : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hnP : ‖P‖ ≤ 1) (hb : IsSelfAdjoint b)
    (hbP : IsHilbertSchmidt (b * P)) (hC : IsHilbertSchmidt (b * P - P * b)) :
    IsTraceClass (P * cfc (fun z : ℂ => f z.re) b * P) := by
  have hAhs : IsHilbertSchmidt (projectionCorner P b) := by
    simpa only [projectionCorner, ← ContinuousLinearMap.mul_def, mul_assoc] using hbP.comp_left P
  have hA := smoothCfc_hilbertSchmidt_isTraceClass hf hcomp hf₀ hf'
    (projectionCorner_selfAdjoint hP hb) hAhs
  have hD := (projectionCorner_smooth_trace_bound hf hcomp hf₀ hf' hP hPP hnP hb hbP hC).1
  simpa only [sub_sub_cancel] using hA.sub hD

theorem smoothCfc_full_taylor_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hEsa : IsSelfAdjoint E)
    (hAhs : IsHilbertSchmidt A) (hE : IsHilbertSchmidt E) :
    IsTraceClass (cfc (fun z : ℂ => deriv f z.re) A * E) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) (A + E) -
        cfc (fun z : ℂ => f z.re) A) -
        operatorTrace (cfc (fun z : ℂ => deriv f z.re) A * E)‖ ≤
          smoothTraceFourierConstant f * hilbertSchmidtNorm E ^ 2 / 2 := by
  have hA1 : IsHilbertSchmidt (A * 1) := by simpa only [mul_one] using hAhs
  have hC : IsHilbertSchmidt (A * 1 - 1 * A) := by
    simp only [mul_one, one_mul, sub_self]
    exact isHilbertSchmidt_zero
  have h := smoothTest_compressed_taylor_bound hf hcomp hf₀ hf' hA hEsa
    (IsSelfAdjoint.one _) (one_mul _) ContinuousLinearMap.norm_id_le hA1 hE hC
  simpa only [one_mul, mul_one, sub_self, hilbertSchmidtNorm, hilbertSchmidtSq_zero,
    ENNReal.toReal_zero, Real.sqrt_zero, zero_mul, zero_add] using h.2

omit [SeparableSpace H] in
theorem operatorTrace_supported_right {P T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hPT : P * T = T) :
    operatorTrace (T * P) = operatorTrace T := by
  have h := operatorTrace_cyclic hT P
  simpa only [← ContinuousLinearMap.mul_def, hPT] using h.symm

def relativeCyclicLinearTerm (P A b : H →L[ℂ] H) (f : ℝ → ℂ) : H →L[ℂ] H :=
  P * cfc (fun z : ℂ => deriv f z.re) b * P * A * P -
    P * cfc (fun z : ℂ => deriv f z.re) b * b * P

omit [SeparableSpace H] in
theorem localizedGenerator_corner_control {P A b : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hPP : P * P = P) (hnP : ‖P‖ ≤ 1)
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b)
    (hbP : IsHilbertSchmidt (b * P))
    (hC : IsHilbertSchmidt (A * P - P * b))
    (hO : IsHilbertSchmidt (A * (1 - P))) :
    IsHilbertSchmidt A ∧ IsHilbertSchmidt (A - projectionCorner P b) ∧
      hilbertSchmidtNorm (A - projectionCorner P b) ≤
        5 * (hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P))) := by
  have hcomm := projectionGenerator_commutator_control hA hb hP hC hO
  have he : A - projectionCorner P b =
      (A * P - P * b) + A * (1 - P) -
        P * (b * P - P * b) := by
    have hPPX (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
    simp only [projectionCorner, mul_sub, mul_one, mul_assoc, hPPX]
    abel
  have hE : IsHilbertSchmidt (A - projectionCorner P b) := by
    rw [he]
    exact (hC.add hO).sub (hcomm.1.comp_left P)
  have hcorner : IsHilbertSchmidt (projectionCorner P b) := by
    simpa only [projectionCorner, ← ContinuousLinearMap.mul_def, mul_assoc] using hbP.comp_left P
  refine ⟨by simpa only [sub_add_cancel] using hE.add hcorner, hE, ?_⟩
  rw [he]
  have hn := (hilbertSchmidtNorm_sub_le (hC.add hO) (hcomm.1.comp_left P)).trans
    (add_le_add (hilbertSchmidtNorm_add_le hC hO)
      ((hilbertSchmidtNorm_mul_contraction_left hcomm.1 hnP).trans hcomm.2))
  simp only [← ContinuousLinearMap.mul_def] at hn
  have hnon := add_nonneg (hilbertSchmidtNorm_nonneg (A * P - P * b))
    (hilbertSchmidtNorm_nonneg (A * (1 - P)))
  linarith only [hn, hnon]

theorem smoothRelativeCorner_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {P A b : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hnP : ‖P‖ ≤ 1) (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b)
    (hAhs : IsHilbertSchmidt A) (hbP : IsHilbertSchmidt (b * P))
    (hC : IsHilbertSchmidt (b * P - P * b)) :
    IsTraceClass (relativeCyclicLinearTerm P A b f) ∧
      IsTraceClass (cfc (fun z : ℂ => f z.re) A -
        P * cfc (fun z : ℂ => f z.re) b * P) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) A -
        P * cfc (fun z : ℂ => f z.re) b * P) -
        operatorTrace (relativeCyclicLinearTerm P A b f)‖ ≤
          smoothTraceFourierConstant f *
            (hilbertSchmidtNorm (A - projectionCorner P b) ^ 2 / 2 +
              hilbertSchmidtNorm (b * P - P * b) *
                hilbertSchmidtNorm (A - projectionCorner P b) +
              5 * hilbertSchmidtNorm (b * P - P * b) ^ 2) := by
  let A₀ := projectionCorner P b
  let E := A - A₀
  let F₀ := cfc (fun z : ℂ => deriv f z.re) A₀
  let F := cfc (fun z : ℂ => deriv f z.re) b
  have hA₀ : IsSelfAdjoint A₀ := projectionCorner_selfAdjoint hP hb
  have hA₀hs : IsHilbertSchmidt A₀ := by
    simpa only [A₀, projectionCorner, ← ContinuousLinearMap.mul_def, mul_assoc] using hbP.comp_left P
  have hE : IsHilbertSchmidt E := hAhs.sub hA₀hs
  have hEsa : IsSelfAdjoint E := hA.sub hA₀
  have he : A₀ + E = A := by dsimp only [E]; abel
  have hfderiv := (contDiff_infty_iff_deriv.mp hf).2
  have hF₀hs : IsHilbertSchmidt F₀ := by
    simpa only [mul_one] using smoothCfc_localized_control hfderiv hcomp.deriv hf' hA₀
      (show IsHilbertSchmidt (A₀ * 1) from by simpa only [mul_one] using hA₀hs)
  have hFP := smoothCfc_localized_control hfderiv hcomp.deriv hf' hb hbP
  have hPFP : IsHilbertSchmidt (P * F * P) := by
    simpa only [F, ← ContinuousLinearMap.mul_def, mul_assoc] using hFP.comp_left P
  have hF₀P : F₀ * P = F₀ := by
    have hs := smoothCfc_intertwiner_eq hfderiv hcomp.deriv hf' hA₀ (IsSelfAdjoint.zero _)
      (1 - P) (by rw [projectionCorner_mul_complement hPP, mul_zero])
    simp only [cfc_apply_zero, Complex.zero_re, hf', map_zero, mul_zero, mul_sub, mul_one] at hs
    exact (sub_eq_zero.mp hs).symm
  have hdef : A₀ * P - P * b = P * (b * P - P * b) := by
    rw [projectionCorner_mul_projection hPP]
    have hPPX (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
    simp only [projectionCorner, mul_sub, mul_assoc, hPPX]
  have hdefHS : IsHilbertSchmidt (A₀ * P - P * b) := by
    rw [hdef]
    exact hC.comp_left P
  have hdefn : hilbertSchmidtNorm (A₀ * P - P * b) ≤
      hilbertSchmidtNorm (b * P - P * b) := by
    rw [hdef]
    exact hilbertSchmidtNorm_mul_contraction_left hC hnP
  have hg := smoothCfc_intertwiner_control hfderiv hcomp.deriv hf' hA₀ hb P hdefHS
  change IsHilbertSchmidt (F₀ * P - P * F) ∧
    hilbertSchmidtNorm (F₀ * P - P * F) ≤
      smoothTraceFourierConstant f * hilbertSchmidtNorm (A₀ * P - P * b) at hg
  have hG : IsHilbertSchmidt (F₀ - P * F * P) := by
    simpa only [← ContinuousLinearMap.mul_def, sub_mul, hF₀P] using hg.1.comp_right P
  have hGn : hilbertSchmidtNorm (F₀ - P * F * P) ≤
      smoothTraceFourierConstant f * hilbertSchmidtNorm (b * P - P * b) := by
    have hn := (hilbertSchmidtNorm_mul_contraction_right hg.1 hnP).trans hg.2
    simp only [sub_mul, hF₀P] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hdefn (smoothTraceFourierConstant_nonneg f))
  have hF₀E := hilbertSchmidt_mul_isTraceClass hF₀hs hE
  have hPFPE := hilbertSchmidt_mul_isTraceClass hPFP hE
  have hPFPEP : IsTraceClass (P * F * P * E * P) := hPFPE.comp_right P
  have hcross := crossChannelProduct_isTraceClass hPP
    (smoothCfc_intertwiner_control hfderiv hcomp.deriv hf' hb hb P hC).1 hC
  have hlin : P * F * P * E * P =
      relativeCyclicLinearTerm P A b f + crossChannelProduct P F b := by
    have hPPX (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
    simp only [relativeCyclicLinearTerm, E, A₀, projectionCorner, crossChannelProduct,
      mul_sub, sub_mul, mul_one, mul_assoc, hPP, hPPX, F]
    noncomm_ring
  have hL : IsTraceClass (relativeCyclicLinearTerm P A b f) := by
    have ht := hPFPEP.sub hcross
    rw [hlin, add_sub_cancel_right] at ht
    exact ht
  have hPFtrace : operatorTrace (P * F * P * E * P) = operatorTrace (P * F * P * E) :=
    operatorTrace_supported_right hPFPE (by
      have hPPX (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
      simp only [mul_assoc, hPPX])
  have hswap :
      ‖operatorTrace (F₀ * E) - operatorTrace (P * F * P * E * P)‖ ≤
        smoothTraceFourierConstant f * hilbertSchmidtNorm (b * P - P * b) *
          hilbertSchmidtNorm E := by
    rw [hPFtrace, ← operatorTrace_sub_traceClass hF₀E hPFPE, ← sub_mul]
    exact ((norm_operatorTrace_le_traceNorm (hilbertSchmidt_mul_isTraceClass hG hE)).trans
      (traceNorm_hilbertSchmidt_mul_le hG hE)).trans
        (mul_le_mul_of_nonneg_right hGn (hilbertSchmidtNorm_nonneg E))
  have hcrossn : ‖operatorTrace (crossChannelProduct P F b)‖ ≤
      smoothTraceFourierConstant f * hilbertSchmidtNorm (b * P - P * b) ^ 2 := by
    have hg' := smoothCfc_intertwiner_control hfderiv hcomp.deriv hf' hb hb P hC
    exact ((crossChannelProduct_trace_norm_le hPP hnP hg'.1 hC).trans
      (mul_le_mul_of_nonneg_right hg'.2 (hilbertSchmidtNorm_nonneg _))).trans_eq (by
        dsimp only [smoothTraceFourierConstant]; ring)
  have htaylor := (smoothCfc_full_taylor_bound hf hcomp hf₀ hf' hA₀ hEsa hA₀hs hE).2
  rw [he] at htaylor
  have hcorner := projectionCorner_smooth_trace_bound hf hcomp hf₀ hf' hP hPP hnP hb hbP hC
  have hfa := smoothCfc_hilbertSchmidt_isTraceClass hf hcomp hf₀ hf' hA hAhs
  have hfa₀ := smoothCfc_hilbertSchmidt_isTraceClass hf hcomp hf₀ hf' hA₀ hA₀hs
  have hfb := smoothCfc_projection_isTraceClass hf hcomp hf₀ hf' hP hPP hnP hb hbP hC
  refine ⟨hL, hfa.sub hfb, ?_⟩
  have hsum :
      operatorTrace (cfc (fun z : ℂ => f z.re) A - P * cfc (fun z : ℂ => f z.re) b * P) -
        operatorTrace (relativeCyclicLinearTerm P A b f) =
      (operatorTrace (cfc (fun z : ℂ => f z.re) A -
          cfc (fun z : ℂ => f z.re) A₀) - operatorTrace (F₀ * E)) +
        (operatorTrace (F₀ * E) - operatorTrace (P * F * P * E * P)) +
        operatorTrace (crossChannelProduct P F b) +
        operatorTrace (cfc (fun z : ℂ => f z.re) A₀ -
          P * cfc (fun z : ℂ => f z.re) b * P) := by
    rw [hlin, operatorTrace_add hL hcross,
      operatorTrace_sub_traceClass hfa hfb, operatorTrace_sub_traceClass hfa hfa₀,
      operatorTrace_sub_traceClass hfa₀ hfb]
    abel
  rw [hsum]
  apply ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
  exact (add_le_add (add_le_add (add_le_add htaylor hswap) hcrossn) hcorner.2).trans_eq
    (by dsimp only [A₀, E]; ring)

theorem smoothRelativeCorner_twoDefect_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {P A b : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hnP : ‖P‖ ≤ 1) (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b)
    (hbP : IsHilbertSchmidt (b * P))
    (hC : IsHilbertSchmidt (A * P - P * b))
    (hO : IsHilbertSchmidt (A * (1 - P))) :
    IsTraceClass (relativeCyclicLinearTerm P A b f) ∧
      IsTraceClass (cfc (fun z : ℂ => f z.re) A -
        P * cfc (fun z : ℂ => f z.re) b * P) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) A -
        P * cfc (fun z : ℂ => f z.re) b * P) -
        operatorTrace (relativeCyclicLinearTerm P A b f)‖ ≤
          43 * smoothTraceFourierConstant f *
            (hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P))) ^ 2 := by
  have hcorn := localizedGenerator_corner_control hP hPP hnP hA hb hbP hC hO
  have hcomm := projectionGenerator_commutator_control hA hb hP hC hO
  have h := smoothRelativeCorner_trace_bound hf hcomp hf₀ hf' hP hPP hnP hA hb
    hcorn.1 hbP hcomm.1
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  let S := hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P))
  have hS : 0 ≤ S := add_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
  have hc : hilbertSchmidtNorm (b * P - P * b) ≤ 2 * S := by
    exact hcomm.2.trans_eq (by dsimp only [S]; ring)
  have he : hilbertSchmidtNorm (A - projectionCorner P b) ≤ 5 * S := hcorn.2.2
  have hK := smoothTraceFourierConstant_nonneg f
  calc
    _ ≤ smoothTraceFourierConstant f * ((5 * S) ^ 2 / 2 + (2 * S) * (5 * S) +
        5 * (2 * S) ^ 2) := by
      gcongr <;> exact hilbertSchmidtNorm_nonneg _
    _ ≤ 43 * smoothTraceFourierConstant f * S ^ 2 := by
      nlinarith only [mul_nonneg hK (sq_nonneg S)]

end HighDimensionalNeumannPolya
