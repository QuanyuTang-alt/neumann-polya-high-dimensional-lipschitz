module

public import HighDimensionalNeumannPolya.RawConvexCoefficientBounds
public import HighDimensionalNeumannPolya.MarkedPositionProfileTrace

/-!
The actual raw square, damped and damping-error kernels with an increment
in the left endpoint. Their heat bounds retain the exponential radial
gain and the damping-error amplitude. No cutoff-dependent dimension
threshold is introduced.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawConvexProfileOperator (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (R s : ℝ) (z w : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : PositionKernelKind) : FreeL2 d →L[ℂ] FreeL2 d :=
  supportedProfileOperator Ω hτ (contDiff_rawPhysicalConvexProduct ha R s z)
    (contDiff_rawPhysicalConvexProduct ha R s w) (rawPhysicalConvexProduct_supported ha R s z)
    (rawPhysicalConvexProduct_supported ha R s w) k

def rawConvexProfileDegree (z : ConvexRetainedPowers) : ℕ :=
  z.powers.m + (z.powers.n + 1) + z.q + z.p

def rawConvexProfileSquareConstant (a : ℝ) (ha : 0 < a)
    (z w : ConvexRetainedPowers) (k : PositionKernelKind) : ℝ :=
  (rawConvexEnvelopeConstant a ha z * rawConvexEnvelopeConstant a ha w) ^ 2 *
    markedOverlapMassBound 0 (2 * (rawConvexProfileDegree z + rawConvexProfileDegree w)) 0 *
      displacementGaussianHeatConstant (fullWeightExponent 0 / 64) (2 * k.degree)

def rawConvexProfileTraceConstant (a : ℝ) (ha : 0 < a)
    (z w : ConvexRetainedPowers) (k : PositionKernelKind) : ℝ :=
  rawConvexEnvelopeConstant a ha z * rawConvexEnvelopeConstant a ha w *
    markedOverlapMassBound 0 (rawConvexProfileDegree z + rawConvexProfileDegree w) 0 *
      displacementGaussianHeatConstant (fullWeightExponent 0 / 64) k.degree

theorem rawConvexProfileSquareConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z w : ConvexRetainedPowers) (k : PositionKernelKind) :
    0 ≤ rawConvexProfileSquareConstant a ha z w k :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (markedOverlapMassBound_nonneg 0 _ _))
    (displacementGaussianHeatConstant_pos _ _).le

theorem rawConvexProfileOperator_heat_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a s : ℝ}
    (ha : 0 < a) (R : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z w : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : PositionKernelKind) :
    let A := rawConvexProfileOperator Ω ha R s z w τ hτ k
    hilbertSchmidtSq A ≤ ENNReal.ofReal
      (rawConvexProfileSquareConstant a ha z w k * k.amplitude τ ^ 2 *
        relativeHeatMass Ω hfinite) ∧
      IsTraceClass (positionProjection Ω * A) ∧
      ‖operatorTrace (positionProjection Ω * A)‖ ≤
        rawConvexProfileTraceConstant a ha z w k * k.amplitude τ *
          relativeHeatMass Ω hfinite := by
  have hf := contDiff_rawPhysicalConvexProduct (d := d) ha R s z
  have hg := contDiff_rawPhysicalConvexProduct (d := d) ha R s w
  have hsf := rawPhysicalConvexProduct_supported (d := d) ha R s z
  have hsg := rawPhysicalConvexProduct_supported (d := d) ha R s w
  have hC := rawConvexEnvelopeConstant_nonneg ha z
  have hD := rawConvexEnvelopeConstant_nonneg ha w
  have hfc := rawPhysicalConvexProduct_control (d := d) ha R hs hs1 z
  have hgc := rawPhysicalConvexProduct_control (d := d) ha R hs hs1 w
  have hl : PhysicalLowerSupported (d := d) (physicalXSymbol 0 ((d : ℝ) / 2) 0)
      0 (rawPhysicalConvexProduct a R s z) := hsf
  have hp : 2 * (|(0 : ℝ) + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    simp only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
      abs_zero, add_zero]
    positivity
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hhs := supportedProfileOperator_highX_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg hl
    hC hD hfc hgc (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp e he k
  have htr := supportedProfile_projection_trace_highX_le Ω hfinite hpos hd hτ hf hg hsf hsg hl
    hC hD hfc hgc (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp e he k
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul] at hhs htr
  refine ⟨hhs.trans_eq ?_,
    (supportedProfile_projection_trace_kernel Ω hfinite hτ hf hg hsf hsg k
      (hhs.trans_lt ENNReal.ofReal_lt_top)).1, htr.trans_eq ?_⟩
  · congr 1
    unfold rawConvexProfileSquareConstant rawConvexProfileDegree relativeHeatMass
    ring
  · unfold rawConvexProfileTraceConstant rawConvexProfileDegree
    ring

theorem rawConvexProfileOperator_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a s : ℝ}
    (ha : 0 < a) (R : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z w : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : PositionKernelKind) :
    let A := rawConvexProfileOperator Ω ha R s z w τ hτ k
    IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
      Real.sqrt (rawConvexProfileSquareConstant a ha z w k) * k.amplitude τ *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := (rawConvexProfileOperator_heat_bound Ω hfinite hpos hd ha R hs hs1 z w τ hτ k).1
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (V := relativeHeatMass Ω hfinite)
    (mul_nonneg (Real.sqrt_nonneg _) (k.amplitude_nonneg τ))
  rw [mul_pow, Real.sq_sqrt (rawConvexProfileSquareConstant_nonneg ha z w k)]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (rawConvexProfileSquareConstant_nonneg ha z w k) (sq_nonneg _))
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) h

theorem rawConvexProfileOperator_damped_eq (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R s : ℝ) (z w : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    rawConvexProfileOperator Ω ha R s z w τ hτ .damped =
      (rawConvexSupportedSymbol ha R s z).operator volume * dampedPositionOperator Ω τ hτ *
        (rawConvexSupportedSymbol ha R s w).operator volume := by
  exact (mul_assoc _ _ _).symm

theorem rawConvexProfileOperator_increment_heat_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z w : ConvexRetainedPowers) (hz : 0 < z.p) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : PositionKernelKind) :
    let A := rawConvexProfileOperator Ω ha R s z w τ hτ k
    hilbertSchmidtSq A ≤ ENNReal.ofReal (Real.exp (-fullWeightExponent 0 * R / 4) *
      rawConvexProfileSquareConstant a ha z w k * k.amplitude τ ^ 2 *
        relativeHeatMass Ω hfinite) ∧
      IsTraceClass (positionProjection Ω * A) ∧
      ‖operatorTrace (positionProjection Ω * A)‖ ≤
        Real.exp (-fullWeightExponent 0 * R / 4) * rawConvexProfileTraceConstant a ha z w k *
          k.amplitude τ * relativeHeatMass Ω hfinite := by
  have hf := contDiff_rawPhysicalConvexProduct (d := d) ha R s z
  have hg := contDiff_rawPhysicalConvexProduct (d := d) ha R s w
  have hsf := rawPhysicalConvexProduct_supported (d := d) ha R s z
  have hsg := rawPhysicalConvexProduct_supported (d := d) ha R s w
  have hC := rawConvexEnvelopeConstant_nonneg ha z
  have hD := rawConvexEnvelopeConstant_nonneg ha w
  have hfc := rawPhysicalConvexProduct_control (d := d) ha R hs hs1 z
  have hgc := rawPhysicalConvexProduct_control (d := d) ha R hs hs1 w
  have hl : PhysicalLowerSupported (d := d) (physicalXSymbol 0 ((d : ℝ) / 2) 0)
      R (rawPhysicalConvexProduct a R s z) := by
    intro y hy
    exact rawPhysicalConvexProduct_increment_zero a hR s z hz y hy.le
  have hp : 2 * (|(0 : ℝ) + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    simp only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
      abs_zero, add_zero]
    positivity
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hhs := supportedProfileOperator_highX_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg hl
    hC hD hfc hgc (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp e he k
  have htr := supportedProfile_projection_trace_highX_le Ω hfinite hpos hd hτ hf hg hsf hsg hl
    hC hD hfc hgc (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp e he k
  refine ⟨hhs.trans_eq ?_,
    (supportedProfile_projection_trace_kernel Ω hfinite hτ hf hg hsf hsg k
      (hhs.trans_lt ENNReal.ofReal_lt_top)).1, htr.trans_eq ?_⟩
  · congr 1
    unfold rawConvexProfileSquareConstant rawConvexProfileDegree relativeHeatMass
    ring
  · unfold rawConvexProfileTraceConstant rawConvexProfileDegree
    ring

theorem rawConvexProfileOperator_increment_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z w : ConvexRetainedPowers) (hz : 0 < z.p) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : PositionKernelKind) :
    let A := rawConvexProfileOperator Ω ha R s z w τ hτ k
    IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
      Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
        Real.sqrt (rawConvexProfileSquareConstant a ha z w k) * k.amplitude τ *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := (rawConvexProfileOperator_increment_heat_bound Ω hfinite hpos hd ha
    hR hs hs1 z w hz τ hτ k).1
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (V := relativeHeatMass Ω hfinite)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (k.amplitude_nonneg τ))
  rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le,
    Real.sq_sqrt (rawConvexProfileSquareConstant_nonneg ha z w k)]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (rawConvexProfileSquareConstant_nonneg ha z w k)) (sq_nonneg _))
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) h

end HighDimensionalNeumannPolya
