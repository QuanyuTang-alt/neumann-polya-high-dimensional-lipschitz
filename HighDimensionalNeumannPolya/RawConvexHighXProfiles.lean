module

public import HighDimensionalNeumannPolya.RawConvexIncrementWords

/-!
High-shell marks of the literal raw products, including the unretained
root. Their commutator and damped profile bounds require only d >= 4.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawHighXEnvelopeConstant (a : ℝ) (ha : 0 < a) (z : ConvexRetainedPowers) : ℝ :=
  2 * rawConvexEnvelopeConstant a ha z * highXMarkConstant 0 0

theorem rawHighXEnvelopeConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z : ConvexRetainedPowers) : 0 ≤ rawHighXEnvelopeConstant a ha z :=
  mul_nonneg (mul_nonneg (by norm_num) (rawConvexEnvelopeConstant_nonneg ha z))
    (highXMarkConstant_nonneg 0 le_rfl)

def rawHighXCommutatorSquareConstant (a : ℝ) (ha : 0 < a)
    (z : ConvexRetainedPowers) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) *
    supportedPolynomialMassBound 0 (rawConvexProfileDegree z + 1)
      (rawHighXEnvelopeConstant a ha z) 0

theorem rawHighXCommutatorSquareConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z : ConvexRetainedPowers) : 0 ≤ rawHighXCommutatorSquareConstant a ha z :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg 0 _ _ _)

def rawHighXCommutatorConstant (a : ℝ) (ha : 0 < a)
    (z : ConvexRetainedPowers) : ℝ :=
  Real.sqrt (rawHighXCommutatorSquareConstant a ha z)

def rawHighXProfileSquareConstant (a : ℝ) (ha : 0 < a)
    (z w : ConvexRetainedPowers) : ℝ :=
  (rawHighXEnvelopeConstant a ha z * rawConvexEnvelopeConstant a ha w) ^ 2 *
    markedOverlapMassBound 0 (2 * (rawConvexProfileDegree z + 1 + rawConvexProfileDegree w)) 0 *
      displacementGaussianHeatConstant (fullWeightExponent 0 / 64) (2 * PositionKernelKind.damped.degree)

theorem rawHighXProfileSquareConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z w : ConvexRetainedPowers) : 0 ≤ rawHighXProfileSquareConstant a ha z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (markedOverlapMassBound_nonneg 0 _ _))
    (displacementGaussianHeatConstant_pos _ _).le

variable {d : ℕ}

def rawHighXSymbol {a : ℝ} (ha : 0 < a) (R s H : ℝ)
    (z : ConvexRetainedPowers) : BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol
    (contDiff_physicalHighXCutoff 0 H (contDiff_rawPhysicalConvexProduct ha R s z))
    ((rawPhysicalConvexProduct_supported ha R s z).highXCutoff H)

theorem rawHighXSymbol_value {a : ℝ} (ha : 0 < a) (R s H : ℝ)
    (z : ConvexRetainedPowers) (ξ : Point d) :
    (rawHighXSymbol ha R s H z).symbol ξ =
      (physicalRealSymbol (rawPhysicalConvexProduct a R s z) ξ *
        Real.smoothTransition (shellX d 0 ξ - H / 2) : ℝ) := by
  change (physicalHighXCutoff 0 0 H (rawPhysicalConvexProduct a R s z)
    (physicalMomentum ξ) : ℂ) = _
  simp only [physicalHighXCutoff, physicalHighMark, physicalRealSymbol,
    physicalXSymbol_physicalMomentum, frozenXSymbol, regularization,
    NNReal.coe_zero, mul_zero, zero_mul, shellX, add_zero]

theorem rawHighXSymbol_mul_letter {a : ℝ} (ha : 0 < a) (R s H : ℝ)
    (z : ConvexRetainedPowers) (u : FixedProductPowers) :
    (rawHighXSymbol (d := d) ha R s H z).operator volume *
        (rawConvexSupportedSymbol ha R s ⟨u, 1, 0⟩).operator volume =
      (rawHighXSymbol ha R s H (z.advance u)).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [boundedSymbolMul, rawHighXSymbol_value, rawConvexSupportedSymbol,
    supportedPolynomialBoundedSymbol, rawPhysicalConvexProduct_symbol,
    ConvexRetainedPowers.advance, FixedProductPowers.combine,
    pow_one, pow_zero, mul_one, pow_add]
  push_cast
  ring

theorem rawHighX_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a s : ℝ}
    (ha : 0 < a) (R H : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : ConvexRetainedPowers) :
    let M := (rawHighXSymbol (d := d) ha R s H z).operator volume
    let P := positionProjection Ω
    IsHilbertSchmidt (M * P - P * M) ∧ hilbertSchmidtNorm (M * P - P * M) ≤
      fixedProductMarkGain 0 .highX H * rawHighXCommutatorConstant a ha z *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hp : 2 * (|(0 : ℝ)| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    norm_num
    positivity
  have h := physicalHighXCutoffCommutator_heat_le Ω hfinite hpos hd
    (contDiff_rawPhysicalConvexProduct ha R s z) (rawPhysicalConvexProduct_supported ha R s z)
    (rawConvexEnvelopeConstant_nonneg ha z) (rawPhysicalConvexProduct_control ha R hs hs1 z)
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp H
  have he : hilbertSchmidtSq (positionCommutator Ω (rawHighXSymbol ha R s H z)) ≤
      ENNReal.ofReal (Real.exp (-fullWeightExponent 0 * H / 4) *
        rawHighXCommutatorSquareConstant a ha z * relativeHeatMass Ω hfinite) := by
    exact h.trans_eq (by
      congr 1
      unfold rawHighXCommutatorSquareConstant rawHighXEnvelopeConstant rawConvexProfileDegree relativeHeatMass
      ring)
  rw [← fixedProductMarkGain_highX_sq] at he
  have hC := rawHighXCommutatorSquareConstant_nonneg ha z
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨he.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (fixedProductMarkGain_pos 0 .highX _).le (Real.sqrt_nonneg _))
  have hn := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (sq_nonneg _) hC) hB) he
  simpa only [rawHighXCommutatorConstant, mul_pow, Real.sq_sqrt hC, mul_assoc,
    positionCommutator, ← ContinuousLinearMap.mul_def] using hn

def rawHighXProfileOperator (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (R s H : ℝ) (z w : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  supportedProfileOperator Ω hτ
    (contDiff_physicalHighXCutoff 0 H (contDiff_rawPhysicalConvexProduct ha R s z))
    (contDiff_rawPhysicalConvexProduct ha R s w)
    ((rawPhysicalConvexProduct_supported ha R s z).highXCutoff H)
    (rawPhysicalConvexProduct_supported ha R s w) .damped

theorem rawHighXProfileOperator_eq (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (R s H : ℝ) (z w : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    rawHighXProfileOperator Ω ha R s H z w τ hτ =
      (rawHighXSymbol ha R s H z).operator volume * dampedPositionOperator Ω τ hτ *
        (rawConvexSupportedSymbol ha R s w).operator volume :=
  (mul_assoc _ _ _).symm

theorem rawHighXProfile_hilbertSchmidt_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a s : ℝ}
    (ha : 0 < a) (R H : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z w : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let L := rawHighXProfileOperator Ω ha R s H z w τ hτ
    IsHilbertSchmidt L ∧ hilbertSchmidtNorm L ≤
      Real.sqrt (fixedProductMarkGain 0 .highX H) *
        Real.sqrt (rawHighXProfileSquareConstant a ha z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hf := contDiff_physicalHighXCutoff (ε := 0) 0 H
    (contDiff_rawPhysicalConvexProduct (d := d) ha R s z)
  have hg := contDiff_rawPhysicalConvexProduct (d := d) ha R s w
  have hsf := (rawPhysicalConvexProduct_supported (d := d) ha R s z).highXCutoff H
  have hsg := rawPhysicalConvexProduct_supported (d := d) ha R s w
  have hfc := (rawPhysicalConvexProduct_control (d := d) ha R hs hs1 z).highXCutoff
    (contDiff_rawPhysicalConvexProduct ha R s z) (rawConvexEnvelopeConstant_nonneg ha z)
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) H
  have hgc := rawPhysicalConvexProduct_control (d := d) ha R hs hs1 w
  have hp : 2 * (|(0 : ℝ) + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| +
      40 * (0 : ℝ≥0) + 1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    norm_num
    positivity
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have h := supportedProfileOperator_highX_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg
    (physicalHighXCutoff_lowerSupported 0 0 H _) (rawHighXEnvelopeConstant_nonneg ha z)
    (rawConvexEnvelopeConstant_nonneg ha w) hfc hgc
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp e he .damped
  have hb : hilbertSchmidtSq (rawHighXProfileOperator Ω ha R s H z w τ hτ) ≤
      ENNReal.ofReal (fixedProductMarkGain 0 .highX H *
        rawHighXProfileSquareConstant a ha z w * relativeHeatMass Ω hfinite) := by
    exact h.trans_eq (by
      congr 1
      unfold rawHighXProfileSquareConstant rawHighXEnvelopeConstant rawConvexProfileDegree fixedProductMarkGain relativeHeatMass PositionKernelKind.amplitude
      ring_nf)
  refine ⟨hb.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (fixedProductMarkGain_pos 0 .highX _).le,
    Real.sq_sqrt (rawHighXProfileSquareConstant_nonneg ha z w)]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (fixedProductMarkGain_pos 0 .highX _).le
      (rawHighXProfileSquareConstant_nonneg ha z w))
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) hb

end HighDimensionalNeumannPolya
