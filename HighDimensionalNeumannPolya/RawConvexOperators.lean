module

public import HighDimensionalNeumannPolya.RawConvexPhysicalProfiles
public import HighDimensionalNeumannPolya.ConvexOperatorDerivatives

/-!
The raw interpolation is built from its actual retained coefficient
operators. Its endpoints are the original retained numerator, and its
operator derivative contains the actual coefficient increments.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawRetainedCoefficient {a : ℝ} (ha : 0 < a) (R : ℝ) (z : FixedProductPowers) :
    BoundedSymbol (Point d) :=
  (rawRetainedRadialProfile ha R ⟨z, 1⟩ (by norm_num)).symbol 0

theorem rawRetainedCoefficient_symbol {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductPowers) (ξ : Point d) :
    (rawRetainedCoefficient ha R z).symbol ξ =
      (shellX d 0 ξ ^ z.m * FrozenTrial.cutoffRoot a (shellX d 0 ξ) ^ (z.n + 1) *
        radialRetainedCutoff R (shellX d 0 ξ) : ℝ) := by
  simp only [rawRetainedCoefficient, CompactRadialProfile.symbol, radialWeightSymbol,
    rawRetainedRadialProfile, retainedNumeratorProfile, radialRetainedCutoff, pow_one]

def rawConvexCoefficientOperator {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductPowers) (s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  ((1 - s : ℝ) : ℂ) • (rawRetainedCoefficient ha R z).operator volume +
    (s : ℂ) • (rawRetainedCoefficient ha (2 * R) z).operator volume

def rawConvexIncrementOperator {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductPowers) : FreeL2 d →L[ℂ] FreeL2 d :=
  (rawRetainedCoefficient ha (2 * R) z).operator volume -
    (rawRetainedCoefficient ha R z).operator volume

theorem rawConvexCoefficientOperator_symbol {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (z : FixedProductPowers) :
    (rawConvexSupportedSymbol (d := d) ha R s ⟨z, 1, 0⟩).operator volume =
      rawConvexCoefficientOperator ha R z s := by
  rw [rawConvexCoefficientOperator, ← boundedSymbolRealScale_operator,
    ← boundedSymbolRealScale_operator, ← boundedSymbolAdd_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalRealSymbol (rawPhysicalConvexProduct a R s ⟨z, 1, 0⟩) ξ : ℂ) = _
  rw [rawPhysicalConvexProduct_symbol]
  simp only [boundedSymbolAdd, boundedSymbolRealScale, rawRetainedCoefficient_symbol,
    pow_one, pow_zero, mul_one, radialCutoffInterpolation]
  push_cast
  ring

theorem rawConvexIncrementOperator_symbol {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (z : FixedProductPowers) :
    (rawConvexSupportedSymbol (d := d) ha R s ⟨z, 0, 1⟩).operator volume =
      rawConvexIncrementOperator ha R z := by
  rw [rawConvexIncrementOperator, ← boundedSymbolSub_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalRealSymbol (rawPhysicalConvexProduct a R s ⟨z, 0, 1⟩) ξ : ℂ) = _
  rw [rawPhysicalConvexProduct_symbol]
  simp only [boundedSymbolSub, rawRetainedCoefficient_symbol, pow_one, pow_zero, mul_one,
    radialCutoffIncrement]
  push_cast
  ring

theorem rawConvexCoefficientOperator_zero {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductPowers) :
    rawConvexCoefficientOperator (d := d) ha R z 0 =
      (rawRetainedCoefficient ha R z).operator volume := by
  rw [← rawConvexCoefficientOperator_symbol]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalRealSymbol (rawPhysicalConvexProduct a R 0 ⟨z, 1, 0⟩) ξ : ℂ) = _
  rw [rawPhysicalConvexProduct_symbol, rawRetainedCoefficient_symbol]
  simp only [radialCutoffInterpolation_zero, pow_one, pow_zero, mul_one]

theorem rawConvexCoefficientOperator_one {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductPowers) :
    rawConvexCoefficientOperator (d := d) ha R z 1 =
      (rawRetainedCoefficient ha (2 * R) z).operator volume := by
  rw [← rawConvexCoefficientOperator_symbol]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalRealSymbol (rawPhysicalConvexProduct a R 1 ⟨z, 1, 0⟩) ξ : ℂ) = _
  rw [rawPhysicalConvexProduct_symbol, rawRetainedCoefficient_symbol]
  simp only [radialCutoffInterpolation_one, pow_one, pow_zero, mul_one]

theorem rawConvexCoefficientOperator_selfAdjoint {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (z : FixedProductPowers) :
    IsSelfAdjoint (rawConvexCoefficientOperator (d := d) ha R z s) := by
  rw [← rawConvexCoefficientOperator_symbol]
  exact BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)

theorem hasDerivAt_rawConvexCoefficientOperator {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (z : FixedProductPowers) :
    HasDerivAt (rawConvexCoefficientOperator (d := d) ha R z)
      (rawConvexIncrementOperator ha R z) s := by
  have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp.smul_const
    ((rawRetainedCoefficient (d := d) ha R z).operator volume)).add
      ((hasDerivAt_id s).ofReal_comp.smul_const
        ((rawRetainedCoefficient (d := d) ha (2 * R) z).operator volume))
  change HasDerivAt (rawConvexCoefficientOperator (d := d) ha R z) _ s at h
  simpa only [rawConvexIncrementOperator, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
    neg_smul, one_smul, neg_add_eq_sub] using h

def rawConvexDampedNumerator (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := rawConvexCoefficientOperator (d := d) ha R
  let u := w fixedLowXRootPowers s
  threeWeightNumerator (positionProjection Ω) u (w fixedLowXXRootPowers s)
    (w fixedLowXSquarePowers s) (u * dampedPositionOperator Ω τ hτ * u)

def rawConvexReference {a : ℝ} (ha : 0 < a) (R s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := rawConvexCoefficientOperator (d := d) ha R
  threeWeightReference (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s)
    (w fixedLowXSquarePowers s)

def rawConvexNumeratorVariation (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := rawConvexCoefficientOperator (d := d) ha R
  let v := rawConvexIncrementOperator (d := d) ha R
  threeWeightDampedVariation (positionProjection Ω) (dampedPositionOperator Ω τ hτ)
    (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
    (v fixedLowXRootPowers) (v fixedLowXXRootPowers) (v fixedLowXSquarePowers)

theorem rawConvexDampedNumerator_selfAdjoint (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    IsSelfAdjoint (rawConvexDampedNumerator Ω ha R τ hτ s) :=
  threeWeightNumerator_selfAdjoint (positionProjection_selfAdjoint Ω)
    (rawConvexCoefficientOperator_selfAdjoint ha R s fixedLowXRootPowers)
    (rawConvexCoefficientOperator_selfAdjoint ha R s fixedLowXXRootPowers)
    (rawConvexCoefficientOperator_selfAdjoint ha R s fixedLowXSquarePowers)
    ((dampedPositionOperator_selfAdjoint Ω hτ).conjugate_self
      (rawConvexCoefficientOperator_selfAdjoint (d := d) ha R s fixedLowXRootPowers))

theorem hasDerivAt_rawConvexDampedNumerator (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    HasDerivAt (rawConvexDampedNumerator Ω ha R τ hτ)
      (rawConvexNumeratorVariation Ω ha R τ hτ s) s :=
  hasDerivAt_threeWeightDamped (positionProjection Ω) (dampedPositionOperator Ω τ hτ)
    (hasDerivAt_rawConvexCoefficientOperator ha R s fixedLowXRootPowers)
    (hasDerivAt_rawConvexCoefficientOperator ha R s fixedLowXXRootPowers)
    (hasDerivAt_rawConvexCoefficientOperator ha R s fixedLowXSquarePowers)

theorem rawConvexDampedNumerator_zero (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    rawConvexDampedNumerator Ω ha R τ hτ 0 = rawRetainedNumerator Ω ha R τ hτ := by
  simp only [rawConvexDampedNumerator, rawConvexCoefficientOperator_zero]
  rfl

theorem rawConvexDampedNumerator_one (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    rawConvexDampedNumerator Ω ha R τ hτ 1 = rawRetainedNumerator Ω ha (2 * R) τ hτ := by
  simp only [rawConvexDampedNumerator, rawConvexCoefficientOperator_one]
  rfl

def rawConvexClassicalValue (a R s : ℝ) (ξ : Point d) : ℝ :=
  let x := shellX d 0 ξ
  let k := FrozenTrial.cutoffRoot a x
  let ρ := radialCutoffInterpolation R s x
  2 * x * k ^ 2 * ρ ^ 2 - k ^ 4 * ρ ^ 3

def rawConvexClassicalDerivative (a R s : ℝ) (ξ : Point d) : ℝ :=
  let x := shellX d 0 ξ
  let k := FrozenTrial.cutoffRoot a x
  let ρ := radialCutoffInterpolation R s x
  let Δ := radialCutoffIncrement R x
  4 * x * k ^ 2 * ρ * Δ - 3 * k ^ 4 * ρ ^ 2 * Δ

theorem rawConvexClassicalValue_endpoints (a R : ℝ) (ξ : Point d) :
    rawConvexClassicalValue a R 0 ξ = rawRetainedClassicalValue a R ξ ∧
      rawConvexClassicalValue a R 1 ξ = rawRetainedClassicalValue a (2 * R) ξ := by
  simp only [rawConvexClassicalValue, rawRetainedClassicalValue,
    radialCutoffInterpolation_zero, radialCutoffInterpolation_one, radialRetainedCutoff]
  exact ⟨trivial, trivial⟩

theorem hasDerivAt_rawConvexClassicalValue (a R s : ℝ) (ξ : Point d) :
    HasDerivAt (fun v => rawConvexClassicalValue a R v ξ)
      (rawConvexClassicalDerivative a R s ξ) s := by
  let x := shellX d 0 ξ
  let k := FrozenTrial.cutoffRoot a x
  have h := (((hasDerivAt_radialCutoffInterpolation R s x).pow 2).const_mul
    (2 * x * k ^ 2)).sub
      (((hasDerivAt_radialCutoffInterpolation R s x).pow 3).const_mul (k ^ 4))
  change HasDerivAt (fun v => rawConvexClassicalValue a R v ξ) _ s at h
  convert h using 1
  dsimp only [rawConvexClassicalDerivative, x, k]
  ring

end HighDimensionalNeumannPolya
