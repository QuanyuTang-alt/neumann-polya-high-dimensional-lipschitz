module

public import HighDimensionalNeumannPolya.MarkedSmoothTrace
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
Convert the exterior square-root Taylor trace to the literal marked
cyclic linear expression. Compact frequency support proves trace
finiteness before any cyclic operation. No global trace-class
assumption on the generator or on its smooth functional calculus is
needed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def markedCyclicLinearTerm (P A b M : H →L[ℂ] H) (f : ℝ → ℂ) : H →L[ℂ] H :=
  P * M * cfc (fun z : ℂ => deriv f z.re) b * P * A * P -
    P * M * cfc (fun z : ℂ => deriv f z.re) b * b * P

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supported_symbol_corner_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (m : BoundedSymbol (Point d)) (R : ℝ≥0)
    (hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) :
    IsTraceClass (positionProjection Ω * m.operator volume * positionProjection Ω) ∧
      operatorTrace (positionProjection Ω * m.operator volume * positionProjection Ω) =
        (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, m.symbol ξ := by
  exact supported_positionMultiplier_trace Ω hfinite R m hs
    (boundedSymbol_norm_sq_integrable_of_support m R (fun ξ hξ =>
      hs ξ (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)))

set_option maxHeartbeats 800000 in
theorem supported_marked_cyclic_taylor {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (m b : BoundedSymbol (Point d)) (hm : ∀ ξ, (m.symbol ξ).im = 0)
    (hmn : ∀ ξ, 0 ≤ (m.symbol ξ).re) (hb : IsSelfAdjoint (b.operator volume))
    (R : ℝ≥0) (hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0)
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsSelfAdjoint A) :
    let P := positionProjection Ω
    let M := m.operator volume
    let W := (boundedSymbolSquareRoot m).operator volume
    IsTraceClass (P * M * P * cfc (fun z : ℂ => f z.re) A * P) ∧
      IsTraceClass (markedCyclicLinearTerm P A (b.operator volume) M f) ∧
      ‖(operatorTrace (P * M * P * cfc (fun z : ℂ => f z.re) A * P) -
          (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, m.symbol ξ * f (b.symbol ξ).re) -
        operatorTrace (markedCyclicLinearTerm P A (b.operator volume) M f)‖ ≤
          smoothTraceFourierConstant f *
            hilbertSchmidtNorm ((A * P - P * b.operator volume) * W) ^ 2 / 2 := by
  dsimp only
  let P := positionProjection Ω
  let M := m.operator volume
  let W := (boundedSymbolSquareRoot m).operator volume
  let X := cfc (fun z : ℂ => f z.re) A
  let F := cfc (fun z : ℂ => deriv f z.re) (b.operator volume)
  let C := A * P - P * b.operator volume
  have hPP : P * P = P := positionProjection_idempotent Ω
  have hPPX (Y : FreeL2 d →L[ℂ] FreeL2 d) : P * (P * Y) = P * Y := by rw [← mul_assoc, hPP]
  have hsP : IsSelfAdjoint P := positionProjection_selfAdjoint Ω
  have hsW : IsSelfAdjoint W := boundedSymbolSquareRoot_selfAdjoint volume m
  have hWW : W * W = M := boundedSymbolSquareRoot_operator_square volume m hm hmn
  have hWP : IsHilbertSchmidt (W * P) :=
    positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite _
      (boundedSymbol_norm_sq_integrable_of_support _ R (fun ξ hξ =>
        boundedSymbolSquareRoot_zero m (hs ξ (by
          simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ))))
  have hPW : IsHilbertSchmidt (P * W) := by
    have h := hWP.adjoint
    change IsHilbertSchmidt ((W.comp P).adjoint) at h
    rw [ContinuousLinearMap.adjoint_comp, hsP.adjoint_eq, hsW.adjoint_eq] at h
    exact h
  have hMFbounded : ∃ K : ℝ≥0, ∀ x, ‖deriv f x‖ ≤ K :=
    smoothTest_bounded (contDiff_infty_iff_deriv.mp hf).2 hcomp.deriv
  let K := hMFbounded.choose
  have hK : ∀ x, ‖deriv f x‖ ≤ K := hMFbounded.choose_spec
  let n := boundedSymbolRealTest b (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable K hK
  have hn : n.operator volume = F :=
    (boundedSymbolRealTest_cfc b (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous K hK).symm
  have hWF : W * F = F * W := by
    rw [← hn]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hwb : b.operator volume * W = W * b.operator volume :=
    boundedSymbol_operator_mul_comm volume _ _
  have hCW : IsHilbertSchmidt (C * W) := by
    have he : C * W = A * (P * W) - P * W * b.operator volume := by
      simp only [C, sub_mul, mul_assoc]
      rw [← hwb]
    rw [he]
    exact (hPW.comp_left A).sub (hPW.comp_right (b.operator volume))
  have hMP := supported_symbol_corner_trace Ω hfinite m R hs
  have hMF := supported_symbol_corner_trace Ω hfinite (boundedSymbolMul m n) R
    (fun ξ hξ => by simp only [boundedSymbolMul, hs ξ hξ, zero_mul])
  have hMbF := supported_symbol_corner_trace Ω hfinite
    (boundedSymbolMul (boundedSymbolMul m n) b) R
    (fun ξ hξ => by simp only [boundedSymbolMul, hs ξ hξ, zero_mul])
  have hMFclass : IsTraceClass (P * M * F * P) := by
    simpa only [boundedSymbolMul_operator, hn, mul_assoc] using hMF.1
  have hMbFclass : IsTraceClass (P * M * F * b.operator volume * P) := by
    simpa only [boundedSymbolMul_operator, hn, mul_assoc] using hMbF.1
  have hXclass : IsTraceClass (P * M * P * X * P) := (hMP.1.comp_right X).comp_right P
  have hleftclass : IsTraceClass (P * M * F * P * A * P) := (hMFclass.comp_right A).comp_right P
  have hLclass : IsTraceClass (markedCyclicLinearTerm P A (b.operator volume) M f) :=
    hleftclass.sub hMbFclass
  have hfirstcyc := operatorTrace_hilbertSchmidt_mul_cyclic hWP (hPW.comp_left X)
  have hefirst : X * (P * W) * (W * P) = X * (P * M * P) := by
    simp only [mul_assoc, ← hWW]
  have hcX := operatorTrace_cyclic hMP.1 X
  have hXP : operatorTrace (P * M * P * X * P) = operatorTrace (P * M * P * X) :=
    operatorTrace_supported_right (hMP.1.comp_right X) (by simp only [mul_assoc, hPPX])
  have hfirst : operatorTrace (W * P * X * P * W) =
      operatorTrace (P * M * P * X * P) := by
    change operatorTrace (W * P * (X * (P * W))) =
      operatorTrace (X * (P * W) * (W * P)) at hfirstcyc
    have hcX' : operatorTrace (X * (P * M * P)) = operatorTrace (P * M * P * X) := by
      exact hcX
    calc
      _ = operatorTrace (X * (P * W) * (W * P)) := by
        simpa only [mul_assoc] using hfirstcyc
      _ = operatorTrace (X * (P * M * P)) := congrArg operatorTrace hefirst
      _ = operatorTrace (P * M * P * X) := hcX'
      _ = _ := hXP.symm
  have hlinearcyc := operatorTrace_hilbertSchmidt_mul_cyclic hWP (hCW.comp_right F)
  have helinear : C * W * F * (W * P) = C * M * F * P := by
    calc
      _ = C * (W * F) * W * P := by simp only [mul_assoc]
      _ = C * (F * W) * W * P := by rw [hWF]
      _ = C * F * M * P := by simp only [mul_assoc, ← hWW]
      _ = _ := by
        have hmF : M * F = F * M := by rw [← hn]; exact boundedSymbol_operator_mul_comm volume _ _
        rw [mul_assoc C F M, ← hmF]
        simp only [mul_assoc]
  have hinnerclass : IsTraceClass (C * M * F * P) := by
    rw [← helinear]
    exact hilbertSchmidt_mul_isTraceClass (hCW.comp_right F) hWP
  have hinnerP := operatorTrace_cyclic hinnerclass P
  have hinnerPP : C * M * F * P * P = C * M * F * P := by rw [mul_assoc, hPP]
  have hbMF : b.operator volume * M * F = M * F * b.operator volume := by
    change b.operator volume * m.operator volume * F = m.operator volume * F * b.operator volume
    rw [← hn, boundedSymbol_operator_mul_comm volume b m, mul_assoc,
      boundedSymbol_operator_mul_comm volume b n]
    simp only [mul_assoc]
  have heleftexpand : P * C * M * F * P =
      P * A * P * M * F * P - P * M * F * b.operator volume * P := by
    simp only [C, mul_sub, sub_mul, mul_assoc]
    rw [show b.operator volume * (M * (F * P)) = M * (F * (b.operator volume * P)) from by
      simpa only [mul_assoc] using congrArg (· * P) hbMF]
    simp only [hPPX]
  have hleftalt : IsTraceClass (P * A * P * M * F * P) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hMFclass.comp_left (P * A)
  have hleftcyc := operatorTrace_cyclic hMFclass (P * A)
  have hleftP : operatorTrace (P * M * F * P * A * P) =
      operatorTrace (P * M * F * P * A) :=
    operatorTrace_supported_right (hMFclass.comp_right A) (by simp only [mul_assoc, hPPX])
  have hlefttrace : operatorTrace (P * A * P * M * F * P) =
      operatorTrace (P * M * F * P * A * P) := by
    have hc : operatorTrace (P * A * P * M * F * P) =
        operatorTrace (P * M * F * P * A) := by
      simpa only [← ContinuousLinearMap.mul_def, mul_assoc, hPPX] using hleftcyc
    exact hc.trans hleftP.symm
  have hlinear : operatorTrace (W * P * C * W * F) =
      operatorTrace (markedCyclicLinearTerm P A (b.operator volume) M f) := by
    change operatorTrace (W * P * (C * W * F)) =
      operatorTrace (C * W * F * (W * P)) at hlinearcyc
    change operatorTrace (P * (C * M * F * P)) =
      operatorTrace (C * M * F * P * P) at hinnerP
    rw [hinnerPP] at hinnerP
    have hi : operatorTrace (C * M * F * P) = operatorTrace (P * C * M * F * P) := by
      simpa only [mul_assoc] using hinnerP.symm
    calc
      _ = operatorTrace (C * W * F * (W * P)) := by simpa only [mul_assoc] using hlinearcyc
      _ = operatorTrace (C * M * F * P) := congrArg operatorTrace helinear
      _ = operatorTrace (P * C * M * F * P) := hi
      _ = operatorTrace (P * A * P * M * F * P) -
          operatorTrace (P * M * F * b.operator volume * P) := by
        rw [heleftexpand, operatorTrace_sub_traceClass hleftalt hMbFclass]
      _ = operatorTrace (P * M * F * P * A * P) -
          operatorTrace (P * M * F * b.operator volume * P) := by rw [hlefttrace]
      _ = _ := (operatorTrace_sub_traceClass hleftclass hMbFclass).symm
  have ht := supported_marked_smooth_taylor hf hcomp hf₀ hf' Ω hfinite m b hm hmn hb R
    (fun ξ hξ => hs ξ (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)) hA
  refine ⟨hXclass, hLclass, ?_⟩
  have hbound := ht.2.2
  change ‖(operatorTrace (W * P * X * P * W) -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, m.symbol ξ * f (b.symbol ξ).re) -
      operatorTrace (W * P * C * W * F)‖ ≤ _ at hbound
  simpa only [hfirst, hlinear] using hbound

end HighDimensionalNeumannPolya
