module

public import HighDimensionalNeumannPolya.RawConvexSignedTaylor

/-!
The exterior weight is the actual free parameter derivative. Its symbol
is normalized with polynomial bounds independent of the dimension.
The linear and quadratic terms give a full exponentially small Taylor error.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawDerivativeNormBound (R : ℝ) : ℝ :=
  4 * rawCoefficientNormBound (2 * R) convexDerivativeQuadraticPowers.powers +
    3 * rawCoefficientNormBound (2 * R) convexDerivativeQuarticPowers.powers

theorem cutoffPolynomial_rawDerivativeNorm :
    CutoffPolynomialBound rawDerivativeNormBound :=
  ((CutoffPolynomialBound.const 4).mul
    (cutoffPolynomial_rawCoefficientNormBound convexDerivativeQuadraticPowers.powers).double).add
    ((CutoffPolynomialBound.const 3).mul
      (cutoffPolynomial_rawCoefficientNormBound convexDerivativeQuarticPowers.powers).double)

variable {d : ℕ}

def rawDerivativeBoundedSymbol {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) : BoundedSymbol (Point d) :=
  boundedSymbolSub
    (boundedSymbolRealScale 4 (rawConvexBoundedSymbol ha hR hs hs1
      convexDerivativeQuadraticPowers (by norm_num [convexDerivativeQuadraticPowers])))
    (boundedSymbolRealScale 3 (rawConvexBoundedSymbol ha hR hs hs1
      convexDerivativeQuarticPowers (by norm_num [convexDerivativeQuarticPowers])))

theorem rawDerivativeBoundedSymbol_value {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ξ : Point d) :
    (rawDerivativeBoundedSymbol ha hR hs hs1).symbol ξ =
      (rawConvexDerivativeSymbol ha R s).symbol ξ := rfl

theorem rawDerivativeBoundedSymbol_operator {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (rawDerivativeBoundedSymbol (d := d) ha hR hs hs1).operator volume =
      (rawConvexDerivativeSymbol ha R s).operator volume :=
  BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)

theorem rawDerivativeBoundedSymbol_bound {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ((rawDerivativeBoundedSymbol (d := d) ha hR hs hs1).bound : ℝ) = rawDerivativeNormBound R := by
  change |(4 : ℝ)| * rawCoefficientNormBound (2 * R) convexDerivativeQuadraticPowers.powers +
    |(3 : ℝ)| * rawCoefficientNormBound (2 * R) convexDerivativeQuarticPowers.powers = _
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), rawDerivativeNormBound]

def rawDerivativeTaylorConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (τ : ℝ≥0) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  smoothTraceFourierConstant f *
    ((Real.sqrt (rawDerivativeNormBound R) / Real.sqrt a) *
      rawHighXDefectConstant a ha R (2 * (R - 1)) convexHighXRootPowers τ) ^ 2 +
    rawDerivativeLinearTraceConstant a ha R q f

theorem cutoffExponential_rawDerivativeTaylor (a : ℝ) (ha : 0 < a)
    (τ : ℝ≥0) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 16)
      (fun R => rawDerivativeTaylorConstant a ha R τ q f) := by
  have hη : 0 < fullWeightExponent 0 / 8 := div_pos (fullWeightExponent_pos 0) (by norm_num)
  have hroot := (cutoffExponential_rawHighXDefect a ha convexHighXRootPowers τ).sq
  rw [show 2 * (fullWeightExponent 0 / 16) = fullWeightExponent 0 / 8 by ring] at hroot
  have hp := ((cutoffPolynomial_rawDerivativeNorm.sqrt).mul
    (CutoffPolynomialBound.const (Real.sqrt a)⁻¹)).pow 2
  have h₁ := (hroot.mul_polynomial hp hη).const_mul (smoothTraceFourierConstant f)
  rw [show fullWeightExponent 0 / 8 / 2 = fullWeightExponent 0 / 16 by ring] at h₁
  have h₂ := (cutoffExponential_rawDerivativeLinearTrace a ha q f).mono
    (show fullWeightExponent 0 / 16 ≤ fullWeightExponent 0 / 8 by
      linarith only [fullWeightExponent_pos 0])
  simpa only [rawDerivativeTaylorConstant, div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm,
    mul_assoc] using h₁.add h₂

theorem rawDampedNumerator_derivative_taylor_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 1 ≤ R) (haR : a ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let M := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    IsTraceClass (P * M * P * cfc (fun z : ℂ => f z.re) A * P) ∧
      ‖operatorTrace (P * M * P * cfc (fun z : ℂ => f z.re) A * P) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ : Point d, (rawConvexClassicalDerivative a R s ξ : ℂ) *
            f (rawConvexClassicalValue a R s ξ)‖ ≤
        rawDerivativeTaylorConstant a ha R τ q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  let m := rawDerivativeBoundedSymbol (d := d) ha hR0 hs hs1
  have hHeq : 2 * (R - 1) / 2 + 1 = R := by ring
  have hm (ξ : Point d) : (m.symbol ξ).im = 0 := by
    rw [rawDerivativeBoundedSymbol_value, rawConvexDerivativeSymbol_value]
    exact Complex.ofReal_im _
  have hx (ξ : Point d) (hξ : shellX d 0 ξ < 2 * (R - 1) / 2 + 1) :
      m.symbol ξ = 0 := by
    rw [hHeq] at hξ
    rw [rawDerivativeBoundedSymbol_value]
    exact rawConvexDerivativeSymbol_high_supported ha hR0 s ξ hξ.le
  have h := rawDampedNumerator_highX_signed_taylor hf hcomp hf₀ hf' Ω hfinite hpos hd ha hR0 hs hs1
    (hHeq.symm ▸ haR) τ hτ m hm (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0)
    (fun ξ hξ => by
      rw [rawDerivativeBoundedSymbol_value]
      exact rawConvexDerivativeSymbol_supported ha R s ξ hξ) hx
  have hlinear := rawDampedNumerator_derivative_linear_trace_bound hf hcomp hf' q hq Ω hfinite hpos
    hd ha hR0 hs hs1 τ hτ
  have hval (ξ : Point d) : m.symbol ξ = (rawConvexClassicalDerivative a R s ξ : ℂ) := by
    rw [rawDerivativeBoundedSymbol_value, rawConvexDerivativeSymbol_value]
  have hbound := rawDerivativeBoundedSymbol_bound (d := d) ha hR0 hs hs1
  have he : m.operator volume = (rawConvexDerivativeSymbol ha R s).operator volume :=
    rawDerivativeBoundedSymbol_operator ha hR0 hs hs1
  dsimp only
  rw [he] at h
  refine ⟨h.1, ?_⟩
  have hn := (norm_le_norm_sub_add _ _).trans (add_le_add h.2.2 hlinear.2)
  simp only [hval] at hn
  exact hn.trans_eq (by
    rw [hbound]
    dsimp only [rawDerivativeTaylorConstant]
    ring)

end HighDimensionalNeumannPolya
