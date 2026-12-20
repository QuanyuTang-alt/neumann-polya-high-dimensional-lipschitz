module

public import HighDimensionalNeumannPolya.SmoothExteriorTrace
public import HighDimensionalNeumannPolya.BoundedSymbolSquareRoot
public import HighDimensionalNeumannPolya.BoundedSymbolTests
public import HighDimensionalNeumannPolya.SmoothTestBound

/-!
The exterior trace Taylor estimate for actual nonnegative frequency
weights. Compact momentum support proves all localization hypotheses.
The free trace is the literal volume times the weighted symbol integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supported_weighted_free_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (m b : BoundedSymbol (Point d)) (hm : ∀ ξ, (m.symbol ξ).im = 0)
    (hmn : ∀ ξ, 0 ≤ (m.symbol ξ).re) (R : ℝ)
    (hs : ∀ ξ, ξ ∉ Metric.closedBall 0 R → m.symbol ξ = 0)
    (f : ℝ → ℂ) (hf : Continuous f) (K : ℝ≥0) (hK : ∀ x, ‖f x‖ ≤ K) :
    let P := positionProjection Ω
    let W := (boundedSymbolSquareRoot m).operator volume
    let F := cfc (fun z : ℂ => f z.re) (b.operator volume)
    IsTraceClass (W * P * P * W * F) ∧
      operatorTrace (W * P * P * W * F) =
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, m.symbol ξ * f (b.symbol ξ).re := by
  dsimp only
  let w := boundedSymbolSquareRoot m
  let n := boundedSymbolRealTest b f hf.measurable K hK
  let P := positionProjection Ω
  let W := w.operator volume
  let F := n.operator volume
  have hw : Integrable (fun ξ => ‖w.symbol ξ‖ ^ 2) :=
    boundedSymbol_norm_sq_integrable_of_support w R (fun ξ hξ =>
      boundedSymbolSquareRoot_zero m (hs ξ hξ))
  have hwn : Integrable (fun ξ => ‖(boundedSymbolMul w n).symbol ξ‖ ^ 2) :=
    boundedSymbol_norm_sq_integrable_of_support _ R (fun ξ hξ => by
      change w.symbol ξ * n.symbol ξ = 0
      rw [boundedSymbolSquareRoot_zero m (hs ξ hξ), zero_mul])
  have hWP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite w hw
  have hPW : IsHilbertSchmidt (P * W) := by
    have h := hWP.adjoint
    change IsHilbertSchmidt ((W.comp P).adjoint) at h
    rw [ContinuousLinearMap.adjoint_comp,
      (positionProjection_selfAdjoint Ω).adjoint_eq,
      (boundedSymbolSquareRoot_selfAdjoint volume m).adjoint_eq] at h
    exact h
  have hpair := positionMultiplier_pairing_trace Ω hfinite w (boundedSymbolMul w n) hw hwn
  have htr := operatorTrace_hilbertSchmidt_mul_cyclic hWP (hPW.comp_right F)
  change operatorTrace (W * P * (P * W * F)) = operatorTrace (P * W * F * (W * P)) at htr
  have hcomm : W * F = F * W := boundedSymbol_operator_mul_comm volume w n
  have he : P * W * F * (W * P) =
      (W * P).adjoint * ((boundedSymbolMul w n).operator volume * P) := by
    change P * W * F * (W * P) = (W.comp P).adjoint * _
    rw [ContinuousLinearMap.adjoint_comp,
      (positionProjection_selfAdjoint Ω).adjoint_eq,
      (boundedSymbolSquareRoot_selfAdjoint volume m).adjoint_eq,
      ← ContinuousLinearMap.mul_def, boundedSymbolMul_operator]
    change P * W * F * (W * P) = P * W * (W * F * P)
    calc
      _ = P * W * (F * W) * P := by simp only [mul_assoc]
      _ = _ := by rw [← hcomm]; simp only [mul_assoc]
  rw [boundedSymbolRealTest_cfc b f hf K hK]
  refine ⟨?_, ?_⟩
  · change IsTraceClass (W * P * P * W * F)
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using
      hilbertSchmidt_mul_isTraceClass hWP (hPW.comp_right F)
  change operatorTrace (W * P * P * W * F) = _
  rw [show W * P * P * W * F = W * P * (P * W * F) from by simp only [mul_assoc],
    htr, he, hpair.2]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    change (starRingEnd ℂ) (w.symbol ξ) * (w.symbol ξ * f (b.symbol ξ).re) = _
    have hc : (starRingEnd ℂ) (w.symbol ξ) = w.symbol ξ := by
      simp only [w, boundedSymbolSquareRoot, Complex.conj_ofReal]
    rw [hc, ← mul_assoc, boundedSymbolSquareRoot_square m hm hmn]

theorem supported_marked_smooth_taylor {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (m b : BoundedSymbol (Point d)) (hm : ∀ ξ, (m.symbol ξ).im = 0)
    (hmn : ∀ ξ, 0 ≤ (m.symbol ξ).re) (hb : IsSelfAdjoint (b.operator volume))
    (R : ℝ) (hs : ∀ ξ, ξ ∉ Metric.closedBall 0 R → m.symbol ξ = 0)
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsSelfAdjoint A) :
    let P := positionProjection Ω
    let W := (boundedSymbolSquareRoot m).operator volume
    let C := A * P - P * b.operator volume
    IsTraceClass (W * P * cfc (fun z : ℂ => f z.re) A * P * W) ∧
      IsTraceClass (W * P * C * W * cfc (fun z : ℂ => deriv f z.re) (b.operator volume)) ∧
      ‖(operatorTrace (W * P * cfc (fun z : ℂ => f z.re) A * P * W) -
        (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, m.symbol ξ * f (b.symbol ξ).re) -
          operatorTrace (W * P * C * W * cfc (fun z : ℂ => deriv f z.re) (b.operator volume))‖ ≤
        smoothTraceFourierConstant f * hilbertSchmidtNorm (C * W) ^ 2 / 2 := by
  dsimp only
  let P := positionProjection Ω
  let W := (boundedSymbolSquareRoot m).operator volume
  have hW : IsSelfAdjoint W := boundedSymbolSquareRoot_selfAdjoint volume m
  have hWP : IsHilbertSchmidt (W * P) := by
    apply positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite (boundedSymbolSquareRoot m)
    exact boundedSymbol_norm_sq_integrable_of_support (boundedSymbolSquareRoot m) R
      (fun ξ hξ => boundedSymbolSquareRoot_zero m (hs ξ hξ))
  have hJ : IsHilbertSchmidt (P * W) := by
    have h := hWP.adjoint
    change IsHilbertSchmidt ((W.comp P).adjoint) at h
    rw [ContinuousLinearMap.adjoint_comp, (positionProjection_selfAdjoint Ω).adjoint_eq,
      hW.adjoint_eq] at h
    exact h
  have hcomm : b.operator volume * W = W * b.operator volume := by
    simpa only [W] using boundedSymbol_operator_mul_comm volume b (boundedSymbolSquareRoot m)
  have hdef : A * (P * W) - P * W * b.operator volume = (A * P - P * b.operator volume) * W := by
    simp only [mul_assoc, sub_mul]
    rw [← hcomm]
  have hadj : (P * W).adjoint = W * P := by
    change (P.comp W).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp, hW.adjoint_eq,
      (positionProjection_selfAdjoint Ω).adjoint_eq]
    rfl
  have hbounded : ∃ K : ℝ≥0, ∀ x, ‖f x‖ ≤ K := smoothTest_bounded hf hcomp
  let K := hbounded.choose
  have hK : ∀ x, ‖f x‖ ≤ K := hbounded.choose_spec
  have hfree := supported_weighted_free_trace Ω hfinite m b hm hmn R hs f hf.continuous K hK
  have hfreeEq : operatorTrace
      (W * (P * (P * (W * cfc (fun z : ℂ => f z.re) (b.operator volume))))) =
      (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, m.symbol ξ * f (b.symbol ξ).re := by
    simpa only [P, W, mul_assoc] using hfree.2
  have ht := smoothExteriorTaylor_trace_bound hf hcomp hf₀ hf' hA hb hJ
  simp only [hadj, hdef] at ht
  simp only [mul_assoc] at ht
  have hbound := ht.2.2.2
  simp only [operatorTrace_sub_traceClass (ht.1.sub ht.2.1) ht.2.2.1,
    operatorTrace_sub_traceClass ht.1 ht.2.1, hfreeEq] at hbound
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_assoc] using ht.1
  · simpa only [mul_assoc] using ht.2.2.1
  · simpa only [mul_assoc] using hbound

end HighDimensionalNeumannPolya
