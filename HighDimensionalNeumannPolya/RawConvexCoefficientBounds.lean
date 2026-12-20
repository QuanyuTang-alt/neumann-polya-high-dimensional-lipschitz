module

public import HighDimensionalNeumannPolya.RawConvexOperators
public import HighDimensionalNeumannPolya.SmallSymbolNormalization
public import HighDimensionalNeumannPolya.CutoffPolynomialBounds

/-!
Explicit polynomial operator bounds for the actual raw coefficients.
The same coefficients have heat commutator controls independent of the
radial cutoff. The interpolation increment has an exponential heat bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawCoefficientNormBound (R : ℝ) (z : FixedProductPowers) : ℝ :=
  (R + 1) ^ z.m * Real.sqrt (R + 1) ^ (z.n + 1)

theorem rawCoefficientNormBound_pos {R : ℝ} (hR : 0 ≤ R) (z : FixedProductPowers) :
    0 < rawCoefficientNormBound R z := by
  unfold rawCoefficientNormBound
  exact mul_pos (pow_pos (by linarith only [hR]) _)
    (pow_pos (Real.sqrt_pos.mpr (by linarith only [hR])) _)

theorem cutoffPolynomial_rawCoefficientNormBound (z : FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawCoefficientNormBound R z) := by
  have h := CutoffPolynomialBound.id.add (CutoffPolynomialBound.const 1)
  exact (h.pow z.m).mul (h.sqrt.pow (z.n + 1))

theorem rawRetainedCoefficient_scalar_bound {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (z : FixedProductPowers) (x : ℝ) :
    |x ^ z.m * FrozenTrial.cutoffRoot a x ^ (z.n + 1) * radialRetainedCutoff R x| ≤
      rawCoefficientNormBound R z := by
  have hB := (rawCoefficientNormBound_pos hR z).le
  by_cases hx : 0 ≤ x
  · by_cases hhi : R + 1 ≤ x
    · rw [radialRetainedCutoff_eq_zero hhi, mul_zero, abs_zero]
      exact hB
    · have hxR : x ≤ R + 1 := (lt_of_not_ge hhi).le
      have hk0 := FrozenTrial.cutoffRoot_nonneg a x
      have hk : FrozenTrial.cutoffRoot a x ≤ Real.sqrt (R + 1) :=
        (FrozenTrial.cutoffRoot_le_sqrt a x).trans (Real.sqrt_le_sqrt hxR)
      rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg (pow_nonneg hx _) (pow_nonneg hk0 _))
        (radialRetainedCutoff_nonneg R x))]
      apply (mul_le_of_le_one_right
        (mul_nonneg (pow_nonneg hx _) (pow_nonneg hk0 _))
        (radialRetainedCutoff_le_one R x)).trans
      exact mul_le_mul (pow_le_pow_left₀ hx hxR z.m)
        (pow_le_pow_left₀ hk0 hk (z.n + 1)) (pow_nonneg hk0 _)
        (pow_nonneg (by linarith only [hR]) _)
  · have hk := FrozenTrial.cutoffRoot_zero ha
      ((lt_of_not_ge hx).le.trans (by positivity))
    rw [hk, zero_pow (Nat.succ_ne_zero z.n), mul_zero, zero_mul, abs_zero]
    exact hB

theorem rawConvexCoefficient_scalar_bound {a R s : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : ConvexRetainedPowers) (hz : 0 < z.q + z.p)
    (x : ℝ) :
    |x ^ z.powers.m * FrozenTrial.cutoffRoot a x ^ (z.powers.n + 1) *
        radialCutoffInterpolation R s x ^ z.q * radialCutoffIncrement R x ^ z.p| ≤
      rawCoefficientNormBound (2 * R) z.powers := by
  have hpow := nonnegative_cutoff_powers_le (radialCutoffInterpolation_nonneg R hs hs1 x)
    (radialCutoffInterpolation_le_one R hs hs1 x) (radialCutoffIncrement_nonneg hR x)
    (radialCutoffIncrement_le_one R x) (radialCutoffInterpolation_le_large hR hs hs1 x)
    (radialCutoffIncrement_le_large R x) z.q z.p hz
  have hprod := rawRetainedCoefficient_scalar_bound ha (by positivity : 0 ≤ 2 * R) z.powers x
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (radialCutoffInterpolation_nonneg R hs hs1 x) _),
    abs_of_nonneg (pow_nonneg (radialCutoffIncrement_nonneg hR x) _), mul_assoc]
  apply (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans
  rw [abs_mul, abs_of_nonneg (radialRetainedCutoff_nonneg (2 * R) x)] at hprod
  exact hprod

theorem rawRetainedCoefficient_norm_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (z : FixedProductPowers) :
    ‖(rawRetainedCoefficient (d := d) ha R z).operator volume‖ ≤ rawCoefficientNormBound R z := by
  apply BoundedSymbol.norm_operator_le_of_small_symbol _ (rawCoefficientNormBound_pos hR z)
  intro ξ
  rw [rawRetainedCoefficient_symbol, Complex.norm_real, Real.norm_eq_abs]
  exact rawRetainedCoefficient_scalar_bound ha hR z _

theorem rawConvexSupportedSymbol_norm_le {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : ConvexRetainedPowers) (hz : 0 < z.q + z.p) :
    ‖(rawConvexSupportedSymbol (d := d) ha R s z).operator volume‖ ≤
      rawCoefficientNormBound (2 * R) z.powers := by
  apply BoundedSymbol.norm_operator_le_of_small_symbol _
    (rawCoefficientNormBound_pos (by positivity : 0 ≤ 2 * R) z.powers)
  intro ξ
  change ‖(physicalRealSymbol (rawPhysicalConvexProduct a R s z) ξ : ℂ)‖ ≤ _
  rw [rawPhysicalConvexProduct_symbol, Complex.norm_real, Real.norm_eq_abs]
  exact rawConvexCoefficient_scalar_bound ha hR hs hs1 z hz _

theorem rawConvexCoefficientOperator_norm_le {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : FixedProductPowers) :
    ‖rawConvexCoefficientOperator (d := d) ha R z s‖ ≤ rawCoefficientNormBound (2 * R) z := by
  rw [← rawConvexCoefficientOperator_symbol]
  exact rawConvexSupportedSymbol_norm_le ha hR hs hs1 ⟨z, 1, 0⟩ (by norm_num)

theorem rawConvexIncrementOperator_norm_le {a R : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (z : FixedProductPowers) :
    ‖rawConvexIncrementOperator (d := d) ha R z‖ ≤ rawCoefficientNormBound (2 * R) z := by
  rw [← rawConvexIncrementOperator_symbol ha R 0 z]
  exact rawConvexSupportedSymbol_norm_le ha hR (by norm_num) (by norm_num)
    ⟨z, 0, 1⟩ (by norm_num)

def rawConvexCommutatorSquareConstant (a : ℝ) (ha : 0 < a)
    (z : ConvexRetainedPowers) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) *
    supportedPolynomialMassBound 0 (z.powers.m + (z.powers.n + 1) + z.q + z.p)
      (rawConvexEnvelopeConstant a ha z) 0

theorem rawConvexCommutatorSquareConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z : ConvexRetainedPowers) : 0 ≤ rawConvexCommutatorSquareConstant a ha z :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg 0 _ _ _)

def rawConvexBoundedSymbol {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : ConvexRetainedPowers) (hz : 0 < z.q + z.p) : BoundedSymbol (Point d) where
  symbol := (rawConvexSupportedSymbol ha R s z).symbol
  measurable := (rawConvexSupportedSymbol ha R s z).measurable
  bound := ⟨rawCoefficientNormBound (2 * R) z.powers,
    (rawCoefficientNormBound_pos (by positivity) z.powers).le⟩
  norm_le ξ := by
    change ‖(physicalRealSymbol (rawPhysicalConvexProduct a R s z) ξ : ℂ)‖ ≤ _
    rw [rawPhysicalConvexProduct_symbol, Complex.norm_real, Real.norm_eq_abs]
    exact rawConvexCoefficient_scalar_bound ha hR hs hs1 z hz _

theorem rawConvexBoundedSymbol_operator {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : ConvexRetainedPowers) (hz : 0 < z.q + z.p) :
    (rawConvexBoundedSymbol (d := d) ha hR hs hs1 z hz).operator volume =
      (rawConvexSupportedSymbol ha R s z).operator volume :=
  BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)

def rawConvexCoefficientLetter {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : FixedProductPowers) :
    ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter (rawConvexBoundedSymbol ha hR hs hs1 ⟨z, 1, 0⟩ (by norm_num))
    ⟨Real.sqrt (rawConvexCommutatorSquareConstant a ha ⟨z, 1, 0⟩), Real.sqrt_nonneg _⟩

theorem rawConvexCoefficientLetter_operator {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : FixedProductPowers) :
    (rawConvexCoefficientLetter (d := d) ha hR hs hs1 z).operator =
      rawConvexCoefficientOperator ha R z s := by
  exact (rawConvexBoundedSymbol_operator ha hR hs hs1 ⟨z, 1, 0⟩ (by norm_num)).trans
    (rawConvexCoefficientOperator_symbol ha R s z)

theorem rawConvexCoefficientLetter_bound {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : FixedProductPowers) :
    ((rawConvexCoefficientLetter (d := d) ha hR hs hs1 z).bound : ℝ) =
      rawCoefficientNormBound (2 * R) z := rfl

theorem rawConvexCoefficientLetter_commutatorBound {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : FixedProductPowers) :
    ((rawConvexCoefficientLetter (d := d) ha hR hs hs1 z).commutatorBound : ℝ) =
      Real.sqrt (rawConvexCommutatorSquareConstant a ha ⟨z, 1, 0⟩) := rfl

theorem rawConvexCoefficientLetter_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : FixedProductPowers) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (rawConvexCoefficientLetter ha hR hs hs1 z) := by
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  have h := rawConvexSupportedSymbol_commutator_heat_le Ω hfinite hpos hd ha R hs hs1 ⟨z, 1, 0⟩
  change hilbertSchmidtSq (positionCommutator Ω
    (rawConvexBoundedSymbol ha hR hs hs1 ⟨z, 1, 0⟩ (by norm_num))) ≤
      ENNReal.ofReal (Real.sqrt (rawConvexCommutatorSquareConstant a ha ⟨z, 1, 0⟩) ^ 2 *
        relativeHeatMass Ω hfinite)
  unfold positionCommutator
  rw [rawConvexBoundedSymbol_operator]
  rw [Real.sq_sqrt (rawConvexCommutatorSquareConstant_nonneg ha ⟨z, 1, 0⟩)]
  exact h

end HighDimensionalNeumannPolya
