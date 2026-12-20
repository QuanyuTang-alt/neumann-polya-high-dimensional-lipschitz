module

public import HighDimensionalNeumannPolya.MarkedCyclicTaylor
public import HighDimensionalNeumannPolya.BoundedSignedSymbols

/-!
The actual signed marked Taylor trace is the difference of its two
nonnegative parts. The estimate uses their literal square roots. All
three scalar integrals and both cyclic traces are proved finite.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supported_symbol_integrable (m : BoundedSymbol (Point d)) (R : ℝ≥0)
    (hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) :
    Integrable m.symbol := by
  have hi : Integrable ((Metric.closedBall 0 (R : ℝ)).indicator
      (fun _ : Point d => (m.bound : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  apply hi.mono' m.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ => by
    by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
    · rw [indicator_of_mem hξ]
      exact m.norm_le ξ
    · rw [indicator_of_notMem hξ, hs ξ (by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ), norm_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem markedCyclicLinearTerm_sub (P A b M N : H →L[ℂ] H) (f : ℝ → ℂ) :
    markedCyclicLinearTerm P A b (M - N) f =
      markedCyclicLinearTerm P A b M f - markedCyclicLinearTerm P A b N f := by
  simp only [markedCyclicLinearTerm, mul_sub, sub_mul]
  abel

set_option maxHeartbeats 600000 in
theorem supported_signed_marked_taylor {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (m b : BoundedSymbol (Point d)) (hm : ∀ ξ, (m.symbol ξ).im = 0)
    (hb : IsSelfAdjoint (b.operator volume))
    (R : ℝ≥0) (hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0)
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsSelfAdjoint A) :
    let P := positionProjection Ω
    let M := m.operator volume
    let C := A * P - P * b.operator volume
    let Wp := (boundedSymbolSquareRoot (boundedSymbolPositivePart m)).operator volume
    let Wn := (boundedSymbolSquareRoot (boundedSymbolNegativePart m)).operator volume
    IsTraceClass (P * M * P * cfc (fun z : ℂ => f z.re) A * P) ∧
      IsTraceClass (markedCyclicLinearTerm P A (b.operator volume) M f) ∧
      ‖(operatorTrace (P * M * P * cfc (fun z : ℂ => f z.re) A * P) -
          (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, m.symbol ξ * f (b.symbol ξ).re) -
        operatorTrace (markedCyclicLinearTerm P A (b.operator volume) M f)‖ ≤
          smoothTraceFourierConstant f *
            (hilbertSchmidtNorm (C * Wp) ^ 2 + hilbertSchmidtNorm (C * Wn) ^ 2) / 2 := by
  dsimp only
  let P := positionProjection Ω
  let X := cfc (fun z : ℂ => f z.re) A
  let p := boundedSymbolPositivePart m
  let n := boundedSymbolNegativePart m
  let Y (u : BoundedSymbol (Point d)) := P * u.operator volume * P * X * P
  let L (u : BoundedSymbol (Point d)) := markedCyclicLinearTerm P A (b.operator volume) (u.operator volume) f
  let I (u : BoundedSymbol (Point d)) := ∫ ξ, u.symbol ξ * f (b.symbol ξ).re
  let V : ℂ := domainVolume (Ω : Set (Point d))
  have hsp (ξ : Point d) (hξ : (R : ℝ) < ‖ξ‖) : p.symbol ξ = 0 :=
    boundedSymbolPositivePart_zero m (hs ξ hξ)
  have hsn (ξ : Point d) (hξ : (R : ℝ) < ‖ξ‖) : n.symbol ξ = 0 :=
    boundedSymbolNegativePart_zero m (hs ξ hξ)
  have hp := supported_marked_cyclic_taylor hf hcomp hf₀ hf' Ω hfinite p b
    (boundedSymbolPositivePart_real m) (boundedSymbolPositivePart_nonneg m) hb R hsp hA
  have hn := supported_marked_cyclic_taylor hf hcomp hf₀ hf' Ω hfinite n b
    (boundedSymbolNegativePart_real m) (boundedSymbolNegativePart_nonneg m) hb R hsn hA
  have hdecomp := boundedSymbol_signed_decomposition_operator volume m hm
  have hY : Y m = Y p - Y n := by
    simp only [Y, hdecomp, p, n, mul_sub, sub_mul]
  have hL : L m = L p - L n := by
    dsimp only [L]
    rw [hdecomp]
    exact markedCyclicLinearTerm_sub P A (b.operator volume) (p.operator volume) (n.operator volume) f
  have hbounded : ∃ K : ℝ≥0, ∀ x, ‖f x‖ ≤ K := smoothTest_bounded hf hcomp
  let K := hbounded.choose
  have hK : ∀ x, ‖f x‖ ≤ K := hbounded.choose_spec
  let F := boundedSymbolRealTest b f hf.continuous.measurable K hK
  have hip : Integrable (fun ξ => p.symbol ξ * f (b.symbol ξ).re) :=
    supported_symbol_integrable (boundedSymbolMul p F) R
      (fun ξ hξ => by simp only [boundedSymbolMul, hsp ξ hξ, zero_mul])
  have hin : Integrable (fun ξ => n.symbol ξ * f (b.symbol ξ).re) :=
    supported_symbol_integrable (boundedSymbolMul n F) R
      (fun ξ hξ => by simp only [boundedSymbolMul, hsn ξ hξ, zero_mul])
  have hI : I m = I p - I n := by
    change (∫ ξ, m.symbol ξ * f (b.symbol ξ).re) = _
    simp_rw [boundedSymbol_signed_decomposition m hm, sub_mul]
    exact integral_sub hip hin
  have hYT : IsTraceClass (Y m) := hY ▸ hp.1.sub hn.1
  have hLT : IsTraceClass (L m) := hL ▸ hp.2.1.sub hn.2.1
  refine ⟨hYT, hLT, ?_⟩
  have he : (operatorTrace (Y m) - V * I m) - operatorTrace (L m) =
      ((operatorTrace (Y p) - V * I p) - operatorTrace (L p)) -
        ((operatorTrace (Y n) - V * I n) - operatorTrace (L n)) := by
    rw [hY, hL, hI, operatorTrace_sub_traceClass hp.1 hn.1,
      operatorTrace_sub_traceClass hp.2.1 hn.2.1]
    ring
  change ‖(operatorTrace (Y m) - V * I m) - operatorTrace (L m)‖ ≤ _
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add hp.2.2 hn.2.2)).trans_eq (by ring)

end HighDimensionalNeumannPolya
