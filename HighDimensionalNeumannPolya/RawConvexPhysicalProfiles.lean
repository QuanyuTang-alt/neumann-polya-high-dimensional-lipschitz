module

public import HighDimensionalNeumannPolya.ConvexRetainedProfiles
public import HighDimensionalNeumannPolya.RawRetainedRadialNumerator

/-!
Actual raw radial products at zero shift, with denominator one.
Polynomial controls use the root and shell directly and do not pass
through an inverse denominator estimate. Their support is the positive
raw shell, so the heat estimates need only d >= 4, independently of R.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawPhysicalProduct (a : ℝ) (z : FixedProductPowers) (y : Point d) : ℝ :=
  physicalXSymbol 0 ((d : ℝ) / 2) 0 y ^ z.m *
    physicalRootSymbol 0 a 0 y ^ (z.n + 1)

def rawProductEnvelopeConstant (a : ℝ) (ha : 0 < a) (z : FixedProductPowers) : ℝ :=
  2 * 6 ^ z.m * (2 * physicalRootEnvelopeConstant 0 a ha 0) ^ (z.n + 1)

theorem rawProductEnvelopeConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z : FixedProductPowers) : 0 ≤ rawProductEnvelopeConstant a ha z := by
  unfold rawProductEnvelopeConstant
  have h := physicalRootEnvelopeConstant_nonneg 0 ha (le_refl (0 : ℝ))
  positivity

theorem contDiff_rawPhysicalProduct {a : ℝ} (ha : 0 < a) (z : FixedProductPowers) :
    ContDiff ℝ 1 (rawPhysicalProduct (d := d) a z) :=
  ((contDiff_physicalXSymbol 0 _ 0).pow z.m).mul
    ((contDiff_physicalRootSymbol 0 ha 0).pow (z.n + 1))

theorem rawPhysicalProduct_supported {a : ℝ} (ha : 0 < a) (z : FixedProductPowers) :
    PhysicalSupported (d := d) 0 0 (rawPhysicalProduct a z) := by
  intro y hy
  have hk : physicalRootSymbol 0 a 0 y = 0 :=
    FrozenTrial.cutoffRoot_zero ha (hy.le.trans (by positivity))
  simp only [rawPhysicalProduct, hk, zero_pow (Nat.succ_ne_zero z.n), mul_zero]

theorem rawPhysicalProduct_control {a : ℝ} (ha : 0 < a) (z : FixedProductPowers) :
    PhysicalPolynomialControl (d := d) 0 0 (z.m + (z.n + 1))
      (rawProductEnvelopeConstant a ha z) (rawPhysicalProduct a z) := by
  have hX := (physicalPolynomialControl_X (d := d) 0
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ))).pow
      (contDiff_physicalXSymbol 0 _ 0) (by positivity) z.m
  have hk := (physicalPolynomialControl_root (d := d) 0 ha
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ))).pow
      (contDiff_physicalRootSymbol 0 ha 0)
      (physicalRootEnvelopeConstant_nonneg 0 ha (le_refl (0 : ℝ))) (z.n + 1)
  have h := hX.mul ((contDiff_physicalXSymbol 0 _ 0).pow z.m)
    ((contDiff_physicalRootSymbol 0 ha 0).pow (z.n + 1))
    (by positivity) (pow_nonneg (mul_nonneg (by norm_num)
      (physicalRootEnvelopeConstant_nonneg 0 ha (le_refl (0 : ℝ)))) _) hk
  norm_num only [NNReal.coe_zero, mul_zero, add_zero, Nat.one_mul] at h
  exact h

theorem rawPhysicalProduct_symbol (a : ℝ) (z : FixedProductPowers) (ξ : Point d) :
    physicalRealSymbol (rawPhysicalProduct a z) ξ =
      shellX d 0 ξ ^ z.m * FrozenTrial.cutoffRoot a (shellX d 0 ξ) ^ (z.n + 1) := by
  rw [physicalRealSymbol, rawPhysicalProduct, physicalXSymbol_physicalMomentum,
    physicalRootSymbol_physicalMomentum]
  have hx : frozenXSymbol (0 : ℝ≥0) ((d : ℝ) / 2) 0 ξ = shellX d 0 ξ := by
    simp only [frozenXSymbol, regularization, NNReal.coe_zero, mul_zero, zero_mul,
      shellX, add_zero]
  simp only [frozenRootSymbol, hx]

def rawPhysicalConvexProduct (a R s : ℝ) (z : ConvexRetainedPowers) : Point d → ℝ :=
  physicalConvexIncrementPower 0 0 R z.p
    (physicalConvexLowXPower 0 0 R s z.q (rawPhysicalProduct a z.powers))

def rawConvexEnvelopeConstant (a : ℝ) (ha : 0 < a) (z : ConvexRetainedPowers) : ℝ :=
  rawProductEnvelopeConstant a ha z.powers *
    (2 * highXMarkConstant 0 0) ^ z.q * (4 * highXMarkConstant 0 0) ^ z.p

theorem rawConvexEnvelopeConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z : ConvexRetainedPowers) : 0 ≤ rawConvexEnvelopeConstant a ha z := by
  unfold rawConvexEnvelopeConstant
  have h := rawProductEnvelopeConstant_nonneg ha z.powers
  have hk := highXMarkConstant_nonneg 0 (le_refl (0 : ℝ))
  positivity

theorem contDiff_rawPhysicalConvexProduct {a : ℝ} (ha : 0 < a)
    (R s : ℝ) (z : ConvexRetainedPowers) :
    ContDiff ℝ 1 (rawPhysicalConvexProduct (d := d) a R s z) :=
  contDiff_physicalConvexIncrementPower 0 R z.p
    (contDiff_physicalConvexLowXPower 0 R s z.q (contDiff_rawPhysicalProduct ha z.powers))

theorem rawPhysicalConvexProduct_supported {a : ℝ} (ha : 0 < a)
    (R s : ℝ) (z : ConvexRetainedPowers) :
    PhysicalSupported (d := d) 0 0 (rawPhysicalConvexProduct a R s z) :=
  ((rawPhysicalProduct_supported ha z.powers).mul_right
    (fun y => physicalConvexLowXMark 0 0 R s y ^ z.q)).mul_right
      (fun y => physicalConvexIncrement 0 0 R y ^ z.p)

theorem rawPhysicalConvexProduct_control {a s : ℝ} (ha : 0 < a)
    (R : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : ConvexRetainedPowers) :
    PhysicalPolynomialControl (d := d) 0 0
      (z.powers.m + (z.powers.n + 1) + z.q + z.p)
      (rawConvexEnvelopeConstant a ha z) (rawPhysicalConvexProduct a R s z) := by
  have hc := (rawPhysicalProduct_control (d := d) ha z.powers).convexLowXPower
    (contDiff_rawPhysicalProduct ha z.powers) (rawProductEnvelopeConstant_nonneg ha z.powers)
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) R hs hs1 z.q
  exact hc.convexIncrementPower
    (contDiff_physicalConvexLowXPower 0 R s z.q (contDiff_rawPhysicalProduct ha z.powers))
    (mul_nonneg (rawProductEnvelopeConstant_nonneg ha z.powers)
      (pow_nonneg (mul_nonneg (by norm_num) (highXMarkConstant_nonneg 0 le_rfl)) _))
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) R z.p

theorem rawPhysicalConvexProduct_symbol (a R s : ℝ) (z : ConvexRetainedPowers)
    (ξ : Point d) :
    physicalRealSymbol (rawPhysicalConvexProduct a R s z) ξ =
      shellX d 0 ξ ^ z.powers.m *
        FrozenTrial.cutoffRoot a (shellX d 0 ξ) ^ (z.powers.n + 1) *
          radialCutoffInterpolation R s (shellX d 0 ξ) ^ z.q *
            radialCutoffIncrement R (shellX d 0 ξ) ^ z.p := by
  have hx : physicalXSymbol (0 : ℝ≥0) ((d : ℝ) / 2) 0 (physicalMomentum ξ) =
      shellX d 0 ξ := by
    rw [physicalXSymbol_physicalMomentum]
    simp only [frozenXSymbol, regularization, NNReal.coe_zero, mul_zero, zero_mul,
      shellX, add_zero]
  change physicalRealSymbol (rawPhysicalProduct a z.powers) ξ *
    radialCutoffInterpolation R s
      (physicalXSymbol 0 ((d : ℝ) / 2) 0 (physicalMomentum ξ)) ^ z.q *
    radialCutoffIncrement R
      (physicalXSymbol 0 ((d : ℝ) / 2) 0 (physicalMomentum ξ)) ^ z.p = _
  rw [rawPhysicalProduct_symbol, hx]

theorem rawPhysicalConvexProduct_increment_zero (a : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (s : ℝ) (z : ConvexRetainedPowers) (hp : 0 < z.p)
    (y : Point d) (hy : physicalXSymbol 0 ((d : ℝ) / 2) 0 y ≤ R) :
    rawPhysicalConvexProduct a R s z y = 0 := by
  change _ * radialCutoffIncrement R _ ^ z.p = 0
  rw [radialCutoffIncrement_eq_zero hR hy, zero_pow (by omega : z.p ≠ 0), mul_zero]

theorem rawPhysicalConvexProduct_increment_high_factor (a : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (s : ℝ) (z : ConvexRetainedPowers) (hp : 0 < z.p) :
    rawPhysicalConvexProduct (d := d) a R s z =
      physicalHighXCutoff 0 0 (2 * (R - 1)) (rawPhysicalConvexProduct a R s z) := by
  funext y
  by_cases hy : physicalXSymbol 0 ((d : ℝ) / 2) 0 y ≤ R
  · rw [physicalHighXCutoff, rawPhysicalConvexProduct_increment_zero a hR s z hp y hy,
      zero_mul]
  · have hmark : physicalHighMark (physicalXSymbol 0 ((d : ℝ) / 2) 0)
        (2 * (R - 1) / 2) y = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith only [lt_of_not_ge hy])
    rw [physicalHighXCutoff, hmark, mul_one]

def rawConvexSupportedSymbol {a : ℝ} (ha : 0 < a) (R s : ℝ)
    (z : ConvexRetainedPowers) : BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol (contDiff_rawPhysicalConvexProduct ha R s z)
    (rawPhysicalConvexProduct_supported ha R s z)

theorem rawConvexSupportedSymbol_commutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a s : ℝ}
    (ha : 0 < a) (R : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : ConvexRetainedPowers) :
    hilbertSchmidtSq (positionCommutator Ω (rawConvexSupportedSymbol ha R s z)) ≤
      ENNReal.ofReal ((6 + 4 / tailHeatDeficit 1) *
        supportedPolynomialMassBound 0 (z.powers.m + (z.powers.n + 1) + z.q + z.p)
          (rawConvexEnvelopeConstant a ha z) 0 * relativeHeatMass Ω hfinite) := by
  have hp : 2 * (|(0 : ℝ)| + 40 * (0 : ℝ≥0) + 1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤
      (d : ℝ) / 2 := by
    simp only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, add_zero]
    positivity
  have h := PhysicalSupported.commutator_heat_le Ω hfinite hpos hd
    (contDiff_rawPhysicalConvexProduct ha R s z) (rawPhysicalConvexProduct_supported ha R s z)
    (rawConvexEnvelopeConstant_nonneg ha z) (rawPhysicalConvexProduct_control ha R hs hs1 z)
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp
  exact h.trans_eq (by congr 1; unfold relativeHeatMass; ring)

theorem rawConvexSupportedSymbol_increment_commutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : ConvexRetainedPowers) (hz : 0 < z.p) :
    hilbertSchmidtSq (positionCommutator Ω (rawConvexSupportedSymbol ha R s z)) ≤
      ENNReal.ofReal (Real.exp (-fullWeightExponent 0 * (2 * (R - 1)) / 4) *
        ((6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound 0
          (z.powers.m + (z.powers.n + 1) + z.q + z.p + 1)
          (2 * rawConvexEnvelopeConstant a ha z * highXMarkConstant 0 0) 0) *
            relativeHeatMass Ω hfinite) := by
  have hp : 2 * (|(0 : ℝ)| + 40 * (0 : ℝ≥0) + 1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤
      (d : ℝ) / 2 := by
    simp only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, add_zero]
    positivity
  have h := physicalHighXCutoffCommutator_heat_le Ω hfinite hpos hd
    (contDiff_rawPhysicalConvexProduct ha R s z) (rawPhysicalConvexProduct_supported ha R s z)
    (rawConvexEnvelopeConstant_nonneg ha z) (rawPhysicalConvexProduct_control ha R hs hs1 z)
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp (2 * (R - 1))
  have he : (supportedPolynomialBoundedSymbol
      (contDiff_physicalHighXCutoff 0 (2 * (R - 1))
        (contDiff_rawPhysicalConvexProduct ha R s z))
      ((rawPhysicalConvexProduct_supported ha R s z).highXCutoff (2 * (R - 1)))).operator volume =
      (rawConvexSupportedSymbol (d := d) ha R s z).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change (physicalHighXCutoff 0 0 (2 * (R - 1))
      (rawPhysicalConvexProduct a R s z) (physicalMomentum ξ) : ℂ) = _
    rw [← rawPhysicalConvexProduct_increment_high_factor a hR s z hz]
    rfl
  unfold positionCommutator at h ⊢
  rw [he] at h
  exact h.trans_eq (by congr 1; unfold relativeHeatMass; ring)

end HighDimensionalNeumannPolya
