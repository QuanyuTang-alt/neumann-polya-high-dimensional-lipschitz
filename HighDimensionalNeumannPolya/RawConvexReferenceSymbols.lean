module

public import HighDimensionalNeumannPolya.RawConvexCoefficientBounds
public import HighDimensionalNeumannPolya.ConvexReferenceDerivative

/-!
The actual zero-shift free reference and its derivative are Fourier
multipliers with their literal classical symbols. The derivative retains
the cutoff increment; product merging preserves all root and cutoff powers.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawConvexReferenceSymbol {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    BoundedSymbol (Point d) :=
  let w (z : FixedProductPowers) := rawConvexSupportedSymbol ha R s ⟨z, 1, 0⟩
  let u := w fixedLowXRootPowers
  let v := w fixedLowXXRootPowers
  let k := w fixedLowXSquarePowers
  boundedSymbolSub (boundedSymbolAdd (boundedSymbolMul v u) (boundedSymbolMul u v))
    (boundedSymbolMul (boundedSymbolMul u k) u)

theorem rawConvexReferenceSymbol_operator {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    (rawConvexReferenceSymbol (d := d) ha R s).operator volume =
      rawConvexReference ha R s := by
  simp only [rawConvexReferenceSymbol, boundedSymbolSub_operator,
    boundedSymbolAdd_operator, boundedSymbolMul_operator,
    rawConvexCoefficientOperator_symbol, rawConvexReference, threeWeightReference]

theorem rawConvexReferenceSymbol_value {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (ξ : Point d) :
    (rawConvexReferenceSymbol ha R s).symbol ξ = (rawConvexClassicalValue a R s ξ : ℂ) := by
  simp only [rawConvexReferenceSymbol, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul]
  simp only [rawConvexSupportedSymbol, supportedPolynomialBoundedSymbol,
    rawPhysicalConvexProduct_symbol, rawConvexClassicalValue,
    fixedLowXRootPowers, fixedLowXXRootPowers, fixedLowXSquarePowers,
    pow_zero, pow_one, mul_one]
  push_cast
  ring

def rawConvexDerivativeSymbol {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    BoundedSymbol (Point d) :=
  boundedSymbolSub
    (boundedSymbolRealScale 4 (rawConvexSupportedSymbol ha R s convexDerivativeQuadraticPowers))
    (boundedSymbolRealScale 3 (rawConvexSupportedSymbol ha R s convexDerivativeQuarticPowers))

theorem rawConvexDerivativeSymbol_value {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (ξ : Point d) :
    (rawConvexDerivativeSymbol ha R s).symbol ξ =
      (rawConvexClassicalDerivative a R s ξ : ℂ) := by
  simp only [rawConvexDerivativeSymbol, boundedSymbolSub, boundedSymbolRealScale,
    rawConvexSupportedSymbol, supportedPolynomialBoundedSymbol,
    rawPhysicalConvexProduct_symbol, convexDerivativeQuadraticPowers,
    convexDerivativeQuarticPowers, rawConvexClassicalDerivative, pow_one]
  push_cast
  ring

theorem rawConvexReferenceVariation_eq_derivativeSymbol {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    let w := rawConvexCoefficientOperator (d := d) ha R
    let v := rawConvexIncrementOperator (d := d) ha R
    threeWeightReferenceVariation (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s)
      (w fixedLowXSquarePowers s) (v fixedLowXRootPowers) (v fixedLowXXRootPowers)
        (v fixedLowXSquarePowers) = (rawConvexDerivativeSymbol ha R s).operator volume := by
  let W (z : FixedProductPowers) := rawConvexSupportedSymbol (d := d) ha R s ⟨z, 1, 0⟩
  let D (z : FixedProductPowers) := rawConvexSupportedSymbol (d := d) ha R s ⟨z, 0, 1⟩
  let U := W fixedLowXRootPowers
  let V := W fixedLowXXRootPowers
  let K := W fixedLowXSquarePowers
  let U' := D fixedLowXRootPowers
  let V' := D fixedLowXXRootPowers
  let K' := D fixedLowXSquarePowers
  let n := boundedSymbolSub
    (boundedSymbolAdd (boundedSymbolAdd (boundedSymbolAdd (boundedSymbolMul V' U)
      (boundedSymbolMul V U')) (boundedSymbolMul U' V)) (boundedSymbolMul U V'))
    (boundedSymbolAdd (boundedSymbolAdd (boundedSymbolMul (boundedSymbolMul U' K) U)
      (boundedSymbolMul (boundedSymbolMul U K') U)) (boundedSymbolMul (boundedSymbolMul U K) U'))
  have he : threeWeightReferenceVariation (U.operator volume) (V.operator volume) (K.operator volume)
      (U'.operator volume) (V'.operator volume) (K'.operator volume) = n.operator volume := by
    simp only [n, boundedSymbolSub_operator, boundedSymbolAdd_operator,
      boundedSymbolMul_operator, threeWeightReferenceVariation]
  have hn : n.operator volume = (rawConvexDerivativeSymbol ha R s).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rw [rawConvexDerivativeSymbol_value]
    simp only [n, U, V, K, U', V', K', W, D, boundedSymbolSub, boundedSymbolAdd,
      boundedSymbolMul, rawConvexSupportedSymbol, supportedPolynomialBoundedSymbol,
      rawPhysicalConvexProduct_symbol, fixedLowXRootPowers, fixedLowXXRootPowers,
      fixedLowXSquarePowers, rawConvexClassicalDerivative, pow_zero, pow_one, mul_one]
    push_cast
    ring
  dsimp only
  rw [← rawConvexCoefficientOperator_symbol ha R s fixedLowXRootPowers,
    ← rawConvexCoefficientOperator_symbol ha R s fixedLowXXRootPowers,
    ← rawConvexCoefficientOperator_symbol ha R s fixedLowXSquarePowers,
    ← rawConvexIncrementOperator_symbol ha R s fixedLowXRootPowers,
    ← rawConvexIncrementOperator_symbol ha R s fixedLowXXRootPowers,
    ← rawConvexIncrementOperator_symbol ha R s fixedLowXSquarePowers]
  exact he.trans hn

theorem hasDerivAt_rawConvexReference {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    HasDerivAt (rawConvexReference (d := d) ha R)
      ((rawConvexDerivativeSymbol ha R s).operator volume) s := by
  have h := hasDerivAt_threeWeightReference
    (hasDerivAt_rawConvexCoefficientOperator (d := d) ha R s fixedLowXRootPowers)
    (hasDerivAt_rawConvexCoefficientOperator (d := d) ha R s fixedLowXXRootPowers)
    (hasDerivAt_rawConvexCoefficientOperator (d := d) ha R s fixedLowXSquarePowers)
  rw [rawConvexReferenceVariation_eq_derivativeSymbol] at h
  exact h

theorem rawConvexSupportedSymbol_supported {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (z : ConvexRetainedPowers) (ξ : Point d)
    (hξ : (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0 : ℝ) < ‖ξ‖) :
    (rawConvexSupportedSymbol ha R s z).symbol ξ = 0 :=
  supportedPolynomialBoundedSymbol_supported (contDiff_rawPhysicalConvexProduct ha R s z)
    (rawPhysicalConvexProduct_supported ha R s z) ξ hξ

theorem rawConvexReferenceSymbol_supported {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (ξ : Point d)
    (hξ : (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0 : ℝ) < ‖ξ‖) :
    (rawConvexReferenceSymbol ha R s).symbol ξ = 0 := by
  simp only [rawConvexReferenceSymbol, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul,
    rawConvexSupportedSymbol_supported ha R s _ ξ hξ, zero_mul, zero_add, sub_self]

theorem rawConvexDerivativeSymbol_supported {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (ξ : Point d)
    (hξ : (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0 : ℝ) < ‖ξ‖) :
    (rawConvexDerivativeSymbol ha R s).symbol ξ = 0 := by
  simp only [rawConvexDerivativeSymbol, boundedSymbolSub, boundedSymbolRealScale,
    rawConvexSupportedSymbol_supported ha R s _ ξ hξ, mul_zero, sub_self]

theorem rawConvexDerivativeSymbol_high_supported {a R : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (s : ℝ) (ξ : Point d) (hx : shellX d 0 ξ ≤ R) :
    (rawConvexDerivativeSymbol ha R s).symbol ξ = 0 := by
  rw [rawConvexDerivativeSymbol_value]
  simp only [rawConvexClassicalDerivative, radialCutoffIncrement_eq_zero hR hx,
    mul_zero, sub_self, Complex.ofReal_zero]

theorem rawConvexSupportedSymbol_mul_letter {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (z : ConvexRetainedPowers) (u : FixedProductPowers) :
    (rawConvexSupportedSymbol (d := d) ha R s z).operator volume *
        (rawConvexSupportedSymbol ha R s ⟨u, 1, 0⟩).operator volume =
      (rawConvexSupportedSymbol ha R s (z.advance u)).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [boundedSymbolMul, rawConvexSupportedSymbol, supportedPolynomialBoundedSymbol,
    rawPhysicalConvexProduct_symbol, ConvexRetainedPowers.advance, FixedProductPowers.combine,
    pow_one, pow_zero, mul_one, pow_add]
  push_cast
  ring

theorem rawConvexReference_selfAdjoint {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    IsSelfAdjoint (rawConvexReference (d := d) ha R s) :=
  threeWeightReference_selfAdjoint
    (rawConvexCoefficientOperator_selfAdjoint ha R s fixedLowXRootPowers)
    (rawConvexCoefficientOperator_selfAdjoint ha R s fixedLowXXRootPowers)
    (rawConvexCoefficientOperator_selfAdjoint ha R s fixedLowXSquarePowers)

end HighDimensionalNeumannPolya
