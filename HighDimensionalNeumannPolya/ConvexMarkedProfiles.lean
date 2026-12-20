module

public import HighDimensionalNeumannPolya.ConvexMarkedWords
public import HighDimensionalNeumannPolya.LowXCutoffMultiplier

/-!
Actual damped profiles with convex retained and increment powers.
The high mark survives the two-kernel estimates. Factoring the right
convex cutoff as a contraction preserves the marked Hilbert--Schmidt bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def convexRetainedMarkedDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R s : ℝ) (k : FixedProductMarkKind) (H : ℝ)
    (z : ConvexRetainedPowers) (w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  supportedProfileOperator Ω hτ
    (contDiff_physicalConvexMarkedRetainedProduct ε ha ht hl r hr R s k H z)
    (contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j)
    (physicalConvexMarkedRetainedProduct_supported ε ha t l r R s k H z)
    (physicalFixedProduct_supported ε ha t l r w.m w.n w.j) .damped

def convexRetainedMarkedDampedSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind)
    (z : ConvexRetainedPowers) (w : FixedProductPowers) : ℝ :=
  (2 * convexRetainedEnvelopeConstant ε a ha δ T z * fixedProductMarkConstant ε T k *
    fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j) ^ 2 *
      markedOverlapMassBound ε
        (2 * ((z.powers.m + (z.powers.n + 1) + z.q + z.p + 1) + (w.m + (w.n + 1)))) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 64) 2

def convexRetainedMarkedDampedTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind)
    (z : ConvexRetainedPowers) (w : FixedProductPowers) : ℝ :=
  (2 * convexRetainedEnvelopeConstant ε a ha δ T z * fixedProductMarkConstant ε T k *
    fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j) *
      markedOverlapMassBound ε
        ((z.powers.m + (z.powers.n + 1) + z.q + z.p + 1) + (w.m + (w.n + 1))) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 64) 1

theorem convexRetainedMarkedDampedSquareConstant_nonneg (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ T : ℝ) (k : FixedProductMarkKind)
    (z : ConvexRetainedPowers) (w : FixedProductPowers) :
    0 ≤ convexRetainedMarkedDampedSquareConstant ε a ha δ T k z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (markedOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ _).le

theorem convexRetainedMarkedDamped_bounds (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H)
    (z : ConvexRetainedPowers) (w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    ProfileRelativeHeatBound Ω hfinite τ .damped
      (convexRetainedMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z w τ hτ)
      (fixedProductMarkGain ε k H)
      (convexRetainedMarkedDampedSquareConstant ε a ha δ T k z w)
      (convexRetainedMarkedDampedTraceConstant ε a ha δ T k z w) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s z
  have hg := contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j
  have hsf := physicalConvexRetainedProduct_supported ε ha t l r R s z
  have hsg := physicalFixedProduct_supported ε ha t l r w.m w.n w.j
  have hC := convexRetainedEnvelopeConstant_nonneg ε ha hδ hT z
  have hD := fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j
  have hfc := physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 z
  have hgc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr w.m w.n w.j
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  cases k
  · have hCx : 0 ≤ 2 * convexRetainedEnvelopeConstant ε a ha δ T z * highXMarkConstant ε T :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highXMarkConstant_nonneg ε hT)
    have hhs := supportedProfileOperator_highX_heat_le Ω hfinite hpos hd hτ
      (contDiff_physicalHighXCutoff t H hf) hg (hsf.highXCutoff H) hsg
      (physicalHighXCutoff_lowerSupported ε t H _) hCx hD
      (hfc.highXCutoff hf hC hT htT H) hgc ht.le htT hp e he .damped
    have htr := supportedProfile_projection_trace_highX_le Ω hfinite hpos hd hτ
      (contDiff_physicalHighXCutoff t H hf) hg (hsf.highXCutoff H) hsg
      (physicalHighXCutoff_lowerSupported ε t H _) hCx hD
      (hfc.highXCutoff hf hC hT htT H) hgc ht.le htT hp e he .damped
    refine ⟨?_, (supportedProfile_projection_trace_kernel Ω hfinite hτ
      (contDiff_physicalHighXCutoff t H hf) hg (hsf.highXCutoff H) hsg .damped
      (hhs.trans_lt ENNReal.ofReal_lt_top)).1, ?_⟩
    · convert hhs using 1 <;> try rfl
      congr 1
      dsimp only [fixedProductMarkGain, convexRetainedMarkedDampedSquareConstant,
        fixedProductMarkConstant, relativeHeatMass,
        PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) / 4 =
        -fullWeightExponent ε * H / 8 by ring]
      ring
    · convert htr using 1 <;> try rfl
      dsimp only [fixedProductMarkGain, convexRetainedMarkedDampedTraceConstant,
        fixedProductMarkConstant, PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) / 4 =
        -fullWeightExponent ε * H / 8 by ring]
      ring
  · have hCg : 0 ≤ 2 * convexRetainedEnvelopeConstant ε a ha δ T z * highGMarkConstant ε :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highGMarkConstant_nonneg ε)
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
      dsimp only [fixedProductMarkGain, convexRetainedMarkedDampedSquareConstant,
        fixedProductMarkConstant, relativeHeatMass,
        PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
        -fullWeightExponent ε * H ^ 2 / 16 by ring]
      ring
    · convert htr using 1 <;> try rfl
      dsimp only [fixedProductMarkGain, convexRetainedMarkedDampedTraceConstant,
        fixedProductMarkConstant, PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
        -fullWeightExponent ε * H ^ 2 / 16 by ring]
      ring

theorem convexRetainedMarkedDamped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H)
    (z : ConvexRetainedPowers) (w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let S := convexRetainedMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
      R s k H z w τ hτ
    IsHilbertSchmidt S ∧ hilbertSchmidtNorm S ≤
      Real.sqrt (fixedProductMarkGain ε k H) *
        Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T k z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hhs := (convexRetainedMarkedDamped_bounds Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hs hs1 hp r hr R k hH z w τ hτ).1
  simp only [PositionKernelKind.amplitude, one_pow, mul_one] at hhs
  have hC := convexRetainedMarkedDampedSquareConstant_nonneg ε a ha δ T k z w
  have hη := (fixedProductMarkGain_pos ε k H).le
  refine ⟨hhs.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hη, Real.sq_sqrt hC]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg hη hC) (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs

def convexLowXCutoffSymbol (ε : ℝ≥0) (t R s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    BoundedSymbol (Point d) where
  symbol ξ := (physicalRealSymbol (physicalConvexLowXMark ε t R s) ξ : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol
      (contDiff_physicalConvexLowXMark ε t R s)).continuous.measurable
  bound := 1
  norm_le ξ := by
    change ‖((radialCutoffInterpolation R s
      (physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ)) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (radialCutoffInterpolation_nonneg R hs hs1 _)]
    exact radialCutoffInterpolation_le_one R hs hs1 _

theorem convexLowXOperator_factor (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w s =
      (fixedProductWordSymbol ε a ha t l (hδ.trans_le hδt) hl r hr w).operator volume *
        (convexLowXCutoffSymbol ε t R s hs hs1).operator volume := by
  rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr w,
    ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (((physicalFixedProduct ε a t l r w.m w.n w.j (physicalMomentum ξ) *
    physicalConvexLowXMark ε t R s (physicalMomentum ξ) ^ 1) *
      physicalConvexIncrement ε t R (physicalMomentum ξ) ^ 0 : ℝ) : ℂ) =
    (physicalFixedProduct ε a t l r w.m w.n w.j (physicalMomentum ξ) : ℂ) *
      (physicalConvexLowXMark ε t R s (physicalMomentum ξ) : ℂ)
  simp only [pow_one, pow_zero, mul_one, Complex.ofReal_mul]

def convexLowXDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr v s *
    dampedPositionOperator Ω τ hτ *
      convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w s

theorem convexMarkedRetainedSymbol_left_damped (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (H : ℝ) (z : ConvexRetainedPowers)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R s k H z).operator volume *
        convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ s =
      convexRetainedMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
        R s k H (z.advance v) w τ hτ *
          (convexLowXCutoffSymbol ε t R s hs hs1).operator volume := by
  rw [convexLowXDampedOperator, ← mul_assoc, ← mul_assoc,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr v,
    convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H z v,
    convexLowXOperator_factor ε ha hδ hδt hl hR hs hs1 r hr w]
  simp only [convexRetainedMarkedDampedOperator, supportedProfileOperator,
    supportedDampedOperator, ← ContinuousLinearMap.mul_def, mul_assoc]
  rfl

theorem convexMarkedRetained_damped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R s k H z).operator volume
    let L := convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ s
    IsHilbertSchmidt (M * L) ∧ hilbertSchmidtNorm (M * L) ≤
      Real.sqrt (fixedProductMarkGain ε k H) *
        Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T k (z.advance v) w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  rw [convexMarkedRetainedSymbol_left_damped Ω ε ha hδ hδt hl hR hs hs1 r hr k H z v w τ hτ]
  have h := convexRetainedMarkedDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hs hs1 hp r hr R k hH (z.advance v) w τ hτ
  exact ⟨h.1.comp_right _, (hilbertSchmidtNorm_mul_contraction_right h.1
    ((convexLowXCutoffSymbol ε t R s hs hs1).norm_operator_le volume)).trans h.2⟩

end HighDimensionalNeumannPolya
