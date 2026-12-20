module

public import HighDimensionalNeumannPolya.ConvexMarkedProfiles
public import HighDimensionalNeumannPolya.WeightedMarkedPositionTrace

/-!
Weighted single-position traces with the actual convex cutoff.
The right endpoint keeps its cutoff inside the two-kernel estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem convexLowXDamped_eq_supported (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ s =
      supportedDampedOperator Ω hτ
        (contDiff_physicalConvexRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s ⟨v, 1, 0⟩)
        (contDiff_physicalConvexRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s ⟨w, 1, 0⟩)
        (physicalConvexRetainedProduct_supported ε ha t l r R s ⟨v, 1, 0⟩)
        (physicalConvexRetainedProduct_supported ε ha t l r R s ⟨w, 1, 0⟩) := by
  rw [convexLowXDampedOperator,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr v,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr w]
  rfl

theorem convexLowXDamped_hilbertSchmidt_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsHilbertSchmidt (convexLowXDampedOperator Ω ε a ha δ t l R
      hδ hδt hl hR r hr v w τ hτ s) ∧
      hilbertSchmidtNorm (convexLowXDampedOperator Ω ε a ha δ t l R
        hδ hδt hl hR r hr v w τ hτ s) ≤
          Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T v w) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf (u : FixedProductPowers) :=
    contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s ⟨u, 1, 0⟩
  have hsupport (u : FixedProductPowers) :=
    physicalConvexRetainedProduct_supported ε ha t l r R s ⟨u, 1, 0⟩
  have hC (u : FixedProductPowers) :=
    convexRetainedEnvelopeConstant_nonneg ε ha hδ hT ⟨u, 1, 0⟩
  have hc (u : FixedProductPowers) :=
    physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 ⟨u, 1, 0⟩
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hheat := supportedDampedOperator_heat_le Ω hfinite hpos hd hτ
    (hf v) (hf w) (hsupport v) (hsupport w) (hC v) (hC w) (hc v) (hc w) ht.le htT hp e he
  have hbound : hilbertSchmidtSq (convexLowXDampedOperator Ω ε a ha δ t l R
      hδ hδt hl hR r hr v w τ hτ s) ≤
        ENNReal.ofReal (fixedLowXDampedPositionConstant ε a ha δ T v w *
          relativeHeatMass Ω hfinite) := by
    rw [convexLowXDamped_eq_supported Ω ε ha hδ hδt hl hR hs hs1 r hr v w τ hτ]
    have hcoeff (u : FixedProductPowers) :
        convexRetainedEnvelopeConstant ε a ha δ T ⟨u, 1, 0⟩ =
          2 * fixedProductEnvelopeConstant ε a ha δ T u.m u.n u.j * highXMarkConstant ε T := by
      simp only [convexRetainedEnvelopeConstant, pow_one, pow_zero, mul_one]
      ring
    simpa only [hcoeff, fixedLowXDampedPositionConstant, relativeHeatMass, Nat.add_zero,
      mul_assoc] using hheat
  refine ⟨hbound.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hD := fixedLowXDampedPositionConstant_nonneg ε a ha δ T v w
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  apply hilbertSchmidtNorm_le_scale_sqrt (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hD]
  exact hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hD hB) hbound

theorem convexMarkedRetained_left_damped_profile (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (H : ℝ) (z : ConvexRetainedPowers)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume *
      convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ s =
        supportedProfileOperator Ω hτ
          (contDiff_physicalConvexMarkedRetainedProduct ε ha (hδ.trans_le hδt) hl r hr
            R s k H (z.advance v))
          (contDiff_physicalConvexRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s ⟨w, 1, 0⟩)
          (physicalConvexMarkedRetainedProduct_supported ε ha t l r R s k H (z.advance v))
          (physicalConvexRetainedProduct_supported ε ha t l r R s ⟨w, 1, 0⟩) .damped := by
  rw [convexLowXDampedOperator, ← mul_assoc, ← mul_assoc,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr v,
    convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H z v,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr w]
  rfl

def convexRetainedMarkedDampedSingleTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers)
    (v w : FixedProductPowers) : ℝ :=
  let u := z.advance v
  (2 * convexRetainedEnvelopeConstant ε a ha δ T u * fixedProductMarkConstant ε T k) *
    convexRetainedEnvelopeConstant ε a ha δ T ⟨w, 1, 0⟩ *
      markedOverlapMassBound ε
        ((u.powers.m + (u.powers.n + 1) + u.q + u.p + 1) + (w.m + (w.n + 1) + 1)) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 64) 1

theorem convexRetainedMarkedDamped_weighted_single_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d)) :
    let P := positionProjection Ω
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
    let L := convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ s
    IsTraceClass (P * m.operator volume * M * L) ∧
      ‖operatorTrace (P * m.operator volume * M * L)‖ ≤ fixedProductMarkGain ε k H *
        ((m.bound : ℝ) * convexRetainedMarkedDampedSingleTraceConstant ε a ha δ T k z v w) *
          relativeHeatMass Ω hfinite := by
  dsimp only
  rw [mul_assoc, convexMarkedRetained_left_damped_profile Ω ε ha hδ hδt hl hR hs hs1 r hr k H z
    v w τ hτ]
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  let u := z.advance v
  have hf := contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s u
  have hg := contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s ⟨w, 1, 0⟩
  have hsf := physicalConvexRetainedProduct_supported ε ha t l r R s u
  have hsg := physicalConvexRetainedProduct_supported ε ha t l r R s ⟨w, 1, 0⟩
  have hC := convexRetainedEnvelopeConstant_nonneg ε ha hδ hT u
  have hD := convexRetainedEnvelopeConstant_nonneg ε ha hδ hT ⟨w, 1, 0⟩
  have hfc := physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 u
  have hgc := physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 ⟨w, 1, 0⟩
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  cases k
  · have hC' : 0 ≤ 2 * convexRetainedEnvelopeConstant ε a ha δ T u * highXMarkConstant ε T :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highXMarkConstant_nonneg ε hT)
    have h := supportedProfile_weighted_projection_trace_highX_le Ω hfinite hpos hd m hτ
      (contDiff_physicalHighXCutoff t H hf) hg (hsf.highXCutoff H) hsg
      (physicalHighXCutoff_lowerSupported ε t H _)
      hC' hD (hfc.highXCutoff hf hC hT htT H) hgc ht.le htT hp e he .damped
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp only [fixedProductMarkGain, convexRetainedMarkedDampedSingleTraceConstant,
      fixedProductMarkConstant, PositionKernelKind.amplitude, PositionKernelKind.degree,
      Nat.add_zero, mul_one]
    rw [show -fullWeightExponent ε * (H / 2) / 4 = -fullWeightExponent ε * H / 8 by ring]
    ring
  · have hC' : 0 ≤ 2 * convexRetainedEnvelopeConstant ε a ha δ T u * highGMarkConstant ε :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highGMarkConstant_nonneg ε)
    have h := supportedProfile_weighted_projection_trace_highG_le Ω hfinite hpos hd m hτ
      (contDiff_physicalHighGCutoff H hf) hg (hsf.highGCutoff H) hsg
      (physicalHighGCutoff_lowerSupported ε H _) (div_nonneg hH (by norm_num))
      hC' hD (hfc.highGCutoff hf hC H) hgc ht.le htT hp e he .damped
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp only [fixedProductMarkGain, convexRetainedMarkedDampedSingleTraceConstant,
      fixedProductMarkConstant, PositionKernelKind.amplitude, PositionKernelKind.degree,
      Nat.add_zero, mul_one]
    rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 = -fullWeightExponent ε * H ^ 2 / 16 by ring]
    ring

end HighDimensionalNeumannPolya
