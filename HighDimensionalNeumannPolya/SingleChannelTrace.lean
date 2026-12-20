module

public import HighDimensionalNeumannPolya.SingleChannelCompression
public import HighDimensionalNeumannPolya.RelativeSmoothHeat

/-!
Trace finiteness and the exact inside-channel trace of the actual
compressed numerator functional calculus.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem involution_conjugate_isTraceClass (U : H →L[ℂ] H)
    {A : H →L[ℂ] H} (hA : IsTraceClass A) : IsTraceClass (U * A * U) := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
    (hA.comp_right U).comp_left U

theorem involution_conjugate_operatorTrace (U : H →L[ℂ] H)
    (hUU : U * U = 1) {A : H →L[ℂ] H} (hA : IsTraceClass A) :
    operatorTrace (U * A * U) = operatorTrace A := by
  have hc := operatorTrace_cyclic (hA.comp_right U) U
  change operatorTrace (U * (A * U)) = operatorTrace ((A * U) * U) at hc
  simpa only [mul_assoc, hUU, mul_one] using hc

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem wholeSpaceNumerator_inside_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsHilbertSchmidt (wholeSpaceNumerator Ω .inside h hk t) := by
  have hM := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite
    (shellProfileSymbol _ _ _ (h.profiles .numerator) (by unfold edgeProfile; fun_prop) t)
    (shellProfileSymbol_norm_sq_integrable (h.profiles .numerator)
      (by unfold edgeProfile; fun_prop) t)
  have hD := wholeSpacePerturbation_isHilbertSchmidt Ω hfinite hpos .inside h hk hroot hd ht ht1
  have he : wholeSpaceNumerator Ω .inside h hk t =
      edgeShellMultiplier h hk t .numerator * positionProjection Ω +
        wholeSpacePerturbation Ω .inside h hk t := by
    rw [wholeSpacePerturbation]
    change wholeSpaceNumerator Ω .inside h hk t =
      edgeShellMultiplier h hk t .numerator * positionProjection Ω +
        (wholeSpaceNumerator Ω .inside h hk t -
          edgeShellMultiplier h hk t .numerator * positionProjection Ω)
    abel
  rw [he]
  exact hM.add hD

theorem wholeSpaceNumerator_inside_smooth_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) :
    IsTraceClass (cfc (fun z : ℂ => f z.re) (wholeSpaceNumerator Ω .inside h hk t)) := by
  have hZ := wholeSpaceNumerator_inside_isHilbertSchmidt Ω hfinite hpos hd h hk hroot ht ht1
  have hzero : IsHilbertSchmidt
      ((0 : FreeL2 d →L[ℂ] FreeL2 d) * (1 : FreeL2 d →L[ℂ] FreeL2 d)) := by
    rw [zero_mul]
    exact isHilbertSchmidt_zero
  have hclass := smoothTest_compressed_difference_isTraceClass hf hcomp hf₀ hf'
    (IsSelfAdjoint.zero (FreeL2 d →L[ℂ] FreeL2 d))
    (wholeSpaceNumerator_selfAdjoint Ω .inside h hk t)
    (IsSelfAdjoint.one (FreeL2 d →L[ℂ] FreeL2 d)) hzero hZ
  simpa only [zero_add, cfc_apply_zero, Complex.zero_re, hf₀, map_zero,
    sub_zero, one_mul, mul_one] using hclass

theorem shellBlockNumerator_smooth_compressed_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) :
    let A := positionBlockProjection Ω *
      cfc (fun z : ℂ => f z.re) (shellBlockNumerator Ω h hk t) * positionBlockProjection Ω
    IsTraceClass A ∧ operatorTrace A =
      operatorTrace (cfc (fun z : ℂ => f z.re) (wholeSpaceNumerator Ω .inside h hk t)) := by
  have hclass := wholeSpaceNumerator_inside_smooth_isTraceClass Ω hfinite hpos hd h hk hroot
    ht ht1 hf hcomp hf₀ hf'
  have hblock := blockFirst_isTraceClass hclass
  dsimp only
  rw [shellBlockNumerator_compressed_cfc Ω h hk t (fun z : ℂ => f z.re)
    (show Continuous (fun z : ℂ => f z.re) from hf.continuous.comp Complex.continuous_re)]
  exact ⟨involution_conjugate_isTraceClass _ hblock,
    (involution_conjugate_operatorTrace _ (positionSwitch_involution Ω) hblock).trans
      (blockFirst_trace hclass)⟩

end HighDimensionalNeumannPolya
