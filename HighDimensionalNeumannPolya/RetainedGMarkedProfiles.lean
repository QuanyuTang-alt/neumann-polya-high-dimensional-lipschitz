module

public import HighDimensionalNeumannPolya.RetainedGMarkedProjectionWords
public import HighDimensionalNeumannPolya.FixedRetainedMarkedProfiles

/-!
One damped position factor between literal retained coefficients with
arbitrary cutoff powers. The marked single trace and square norm both
retain their high-g gain, uniformly in the cutoff thresholds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def retainedGSupportedSymbol (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) (z : RetainedGPowers) : BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol (contDiff_physicalRetainedGPower ε ha ht hl r hr R G z)
    (physicalRetainedGPower_supported ε ha t l r R G z)

theorem retainedGSupportedSymbol_mul (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) (z w : RetainedGPowers) (ξ : Point d) :
    (retainedGSupportedSymbol ε ha ht hl r hr R G (z.combine w)).symbol ξ =
      (retainedGSupportedSymbol ε ha ht hl r hr R G z).symbol ξ *
        (retainedGSupportedSymbol ε ha ht hl r hr R G w).symbol ξ := by
  change (physicalRetainedGPower ε a t l r R G (z.combine w) (physicalMomentum ξ) : ℂ) = _
  rw [← physicalRetainedGPower_mul, Complex.ofReal_mul]
  rfl

theorem retainedGSupportedSymbol_operator_mul (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) (z w : RetainedGPowers) :
    (retainedGSupportedSymbol ε ha ht hl r hr R G (z.combine w)).operator volume =
      (retainedGSupportedSymbol ε ha ht hl r hr R G z).operator volume *
        (retainedGSupportedSymbol ε ha ht hl r hr R G w).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact retainedGSupportedSymbol_mul ε ha ht hl r hr R G z w

theorem retainedGMarkedSymbol_mul_supported (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z w : RetainedGPowers) :
    (retainedGMarkedSymbol ε ha ht hl r hr R G H (z.combine w)).operator volume =
      (retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume *
        (retainedGSupportedSymbol ε ha ht hl r hr R G w).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalHighGCutoff ε H (physicalRetainedGPower ε a t l r R G (z.combine w))
      (physicalMomentum ξ) : ℂ) =
    (physicalHighGCutoff ε H (physicalRetainedGPower ε a t l r R G z)
      (physicalMomentum ξ) : ℂ) *
    (physicalRetainedGPower ε a t l r R G w (physicalMomentum ξ) : ℂ)
  simp only [physicalHighGCutoff, ← physicalRetainedGPower_mul, Complex.ofReal_mul]
  ring

def retainedGDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) (z w : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  supportedDampedOperator Ω hτ
    (contDiff_physicalRetainedGPower ε ha ht hl r hr R G z)
    (contDiff_physicalRetainedGPower ε ha ht hl r hr R G w)
    (physicalRetainedGPower_supported ε ha t l r R G z)
    (physicalRetainedGPower_supported ε ha t l r R G w)

def retainedGMarkedDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z w : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  supportedProfileOperator Ω hτ
    (contDiff_physicalHighGCutoff H (contDiff_physicalRetainedGPower ε ha ht hl r hr R G z))
    (contDiff_physicalRetainedGPower ε ha ht hl r hr R G w)
    ((physicalRetainedGPower_supported ε ha t l r R G z).highGCutoff H)
    (physicalRetainedGPower_supported ε ha t l r R G w) .damped

theorem retainedGMarkedSymbol_left_damped (Ω : Opens (Point d)) (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z v w : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    (retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume *
      retainedGDampedOperator Ω ε ha ht hl r hr R G v w τ hτ =
    retainedGMarkedDampedOperator Ω ε ha ht hl r hr R G H (z.combine v) w τ hτ := by
  change _ * ((retainedGSupportedSymbol ε ha ht hl r hr R G v).operator volume *
    (dampedPositionOperator Ω τ hτ *
      (retainedGSupportedSymbol ε ha ht hl r hr R G w).operator volume)) = _
  rw [← mul_assoc, ← retainedGMarkedSymbol_mul_supported]
  rfl

def retainedGDampedSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : RetainedGPowers) : ℝ :=
  (retainedGEnvelopeConstant ε a ha δ T z * retainedGEnvelopeConstant ε a ha δ T w) ^ 2 *
    frozenOverlapMassBound ε (2 * (z.degree + w.degree)) T *
      displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2

def retainedGMarkedDampedSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : RetainedGPowers) : ℝ :=
  (2 * retainedGEnvelopeConstant ε a ha δ T z * highGMarkConstant ε *
    retainedGEnvelopeConstant ε a ha δ T w) ^ 2 *
      markedOverlapMassBound ε (2 * ((z.degree + 1) + w.degree)) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) 2

def retainedGMarkedDampedTraceConstant (ε :ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : RetainedGPowers) : ℝ :=
  (2 * retainedGEnvelopeConstant ε a ha δ T z * highGMarkConstant ε *
    retainedGEnvelopeConstant ε a ha δ T w) *
      markedOverlapMassBound ε ((z.degree + 1) + w.degree) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) 1

theorem retainedGDampedSquareConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : RetainedGPowers) : 0 ≤ retainedGDampedSquareConstant ε a ha δ T z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ _).le

theorem retainedGMarkedDampedSquareConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : RetainedGPowers) : 0 ≤ retainedGMarkedDampedSquareConstant ε a ha δ T z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (markedOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ _).le

theorem retainedGMarkedDamped_bounds (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z w : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    ProfileRelativeHeatBound Ω hfinite τ .damped
      (retainedGMarkedDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G H z w τ hτ)
      (fixedProductMarkGain ε .highG H)
      (retainedGMarkedDampedSquareConstant ε a ha δ T z w)
      (retainedGMarkedDampedTraceConstant ε a ha δ T z w) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hf := contDiff_physicalRetainedGPower ε ha ht hl r hr R G z
  have hg := contDiff_physicalRetainedGPower ε ha ht hl r hr R G w
  have hsf := physicalRetainedGPower_supported ε ha t l r R G z
  have hsg := physicalRetainedGPower_supported ε ha t l r R G w
  have hC := retainedGEnvelopeConstant_nonneg ε ha hδ (ht.le.trans htT) z
  have hD := retainedGEnvelopeConstant_nonneg ε ha hδ (ht.le.trans htT) w
  have hfc := physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G z
  have hgc := physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G w
  have hCg : 0 ≤ 2 * retainedGEnvelopeConstant ε a ha δ T z * highGMarkConstant ε :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (highGMarkConstant_nonneg ε)
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hhs := supportedProfileOperator_highG_heat_le Ω hfinite hpos hd hτ
    (contDiff_physicalHighGCutoff H hf) hg (hsf.highGCutoff H) hsg
    (physicalHighGCutoff_lowerSupported ε H _) (div_nonneg hH (by norm_num))
    hCg hD (hfc.highGCutoff hf hC H) hgc ht.le htT hp e he .damped
  have htr := supportedProfile_projection_trace_highG_le Ω hfinite hpos hd hτ
    (contDiff_physicalHighGCutoff H hf) hg (hsf.highGCutoff H) hsg
    (physicalHighGCutoff_lowerSupported ε H _) (div_nonneg hH (by norm_num))
    hCg hD (hfc.highGCutoff hf hC H) hgc ht.le htT hp e he .damped
  refine ⟨?_, (supportedProfile_projection_trace_kernel Ω hfinite hτ
    (contDiff_physicalHighGCutoff H hf) hg (hsf.highGCutoff H) hsg .damped
    (hhs.trans_lt ENNReal.ofReal_lt_top)).1, ?_⟩
  · convert hhs using 1 <;> try rfl
    congr 1
    dsimp only [fixedProductMarkGain, retainedGMarkedDampedSquareConstant, relativeHeatMass,
      PositionKernelKind.amplitude, PositionKernelKind.degree]
    rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
      -fullWeightExponent ε * H ^ 2 / 16 by ring]
    ring
  · convert htr using 1 <;> try rfl
    dsimp only [fixedProductMarkGain, retainedGMarkedDampedTraceConstant,
      PositionKernelKind.amplitude, PositionKernelKind.degree]
    rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
      -fullWeightExponent ε * H ^ 2 / 16 by ring]
    ring

theorem retainedGDamped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) (z w : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let S := retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G z w τ hτ
    IsHilbertSchmidt S ∧ hilbertSchmidtNorm S ≤
      Real.sqrt (retainedGDampedSquareConstant ε a ha δ T z w) *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hhs : hilbertSchmidtSq
      (retainedGDampedOperator Ω ε ha ht hl r hr R G z w τ hτ) ≤
        ENNReal.ofReal (retainedGDampedSquareConstant ε a ha δ T z w *
          relativeHeatMass Ω hfinite) := by
    simpa only [retainedGDampedOperator, retainedGDampedSquareConstant, relativeHeatMass,
      mul_assoc] using supportedDampedOperator_heat_le Ω hfinite hpos hd hτ
        (contDiff_physicalRetainedGPower ε ha ht hl r hr R G z)
        (contDiff_physicalRetainedGPower ε ha ht hl r hr R G w)
        (physicalRetainedGPower_supported ε ha t l r R G z)
        (physicalRetainedGPower_supported ε ha t l r R G w)
        (retainedGEnvelopeConstant_nonneg ε ha hδ (ht.le.trans htT) z)
        (retainedGEnvelopeConstant_nonneg ε ha hδ (ht.le.trans htT) w)
        (physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G z)
        (physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G w) ht.le htT hp e he
  refine ⟨hhs.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (retainedGDampedSquareConstant_nonneg ε a ha δ T z w)]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (retainedGDampedSquareConstant_nonneg ε a ha δ T z w)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs

theorem retainedGMarkedDamped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z w : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let S := retainedGMarkedDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G H z w τ hτ
    IsHilbertSchmidt S ∧ hilbertSchmidtNorm S ≤
      Real.sqrt (fixedProductMarkGain ε .highG H) *
        Real.sqrt (retainedGMarkedDampedSquareConstant ε a ha δ T z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hhs := (retainedGMarkedDamped_bounds Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hp
    r hr R G hH z w τ hτ).1
  simp only [PositionKernelKind.amplitude, one_pow, mul_one] at hhs
  have hC := retainedGMarkedDampedSquareConstant_nonneg ε a ha δ T z w
  have hη := (fixedProductMarkGain_pos ε .highG H).le
  refine ⟨hhs.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hη, Real.sq_sqrt hC]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg hη hC) (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs

end HighDimensionalNeumannPolya
