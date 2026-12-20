module

public import HighDimensionalNeumannPolya.FixedRetainedMarkedWords
public import HighDimensionalNeumannPolya.FixedProductMarkedMixedWords

/-!
Supported damped profiles with all retained cutoff powers and a high mark.
The literal endpoint merge and the actual two-kernel estimates give both
the single relative trace and the Hilbert--Schmidt bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def FixedProductRetainedPowers.merge (z : FixedProductRetainedPowers)
    (v : FixedProductPowers) : FixedProductRetainedPowers := ⟨z.powers.combine v, z.q⟩

theorem fixedProductMarkedRetainedSymbol_mul_unmarked_operator (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers)
    (v : FixedProductPowers) :
    (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R k H z).operator volume *
        (fixedProductWordSymbol ε a ha t l ht hl r hr v).operator volume =
      (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R k H (z.merge v)).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  cases k <;> change
    (physicalMarkedRetainedProduct ε a t l r R _ H z (physicalMomentum ξ) : ℂ) *
      (physicalFixedProduct ε a t l r v.m v.n v.j (physicalMomentum ξ) : ℂ) =
      (physicalMarkedRetainedProduct ε a t l r R _ H (z.merge v) (physicalMomentum ξ) : ℂ)
  all_goals
    simp only [physicalMarkedRetainedProduct, physicalHighXCutoff, physicalHighGCutoff,
      physicalFixedRetainedProduct, physicalLowXPower, physicalFixedProduct,
      FixedProductRetainedPowers.merge, FixedProductPowers.combine,
      pow_add, pow_one, Complex.ofReal_mul]
    ring

def fixedRetainedMarkedDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) (H : ℝ)
    (z : FixedProductRetainedPowers) (w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  supportedProfileOperator Ω hτ
    (contDiff_physicalMarkedRetainedProduct ε ha ht hl r hr R k H z)
    (contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j)
    (physicalMarkedRetainedProduct_supported ε ha t l r R k H z)
    (physicalFixedProduct_supported ε ha t l r w.m w.n w.j) .damped

def fixedRetainedMarkedDampedSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind)
    (z : FixedProductRetainedPowers) (w : FixedProductPowers) : ℝ :=
  (2 * fixedRetainedEnvelopeConstant ε a ha δ T z * fixedProductMarkConstant ε T k *
    fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j) ^ 2 *
      markedOverlapMassBound ε
        (2 * ((z.powers.m + (z.powers.n + 1) + z.q + 1) + (w.m + (w.n + 1)))) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 64) 2

def fixedRetainedMarkedDampedTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind)
    (z : FixedProductRetainedPowers) (w : FixedProductPowers) : ℝ :=
  (2 * fixedRetainedEnvelopeConstant ε a ha δ T z * fixedProductMarkConstant ε T k *
    fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j) *
      markedOverlapMassBound ε
        ((z.powers.m + (z.powers.n + 1) + z.q + 1) + (w.m + (w.n + 1))) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 64) 1

theorem fixedRetainedMarkedDampedSquareConstant_nonneg (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ T : ℝ) (k : FixedProductMarkKind)
    (z : FixedProductRetainedPowers) (w : FixedProductPowers) :
    0 ≤ fixedRetainedMarkedDampedSquareConstant ε a ha δ T k z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (markedOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ _).le

theorem fixedProductMarkedRetainedSymbol_left_damped (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) (H : ℝ)
    (z : FixedProductRetainedPowers) (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R k H z).operator volume *
        frozenFixedProductDampedOperator Ω ε a ha t l ht hl r hr
          v.m v.n v.j w.m w.n w.j τ hτ =
      fixedRetainedMarkedDampedOperator Ω ε a ha t l ht hl r hr R k H (z.merge v) w τ hτ := by
  change _ * ((fixedProductWordSymbol ε a ha t l ht hl r hr v).operator volume *
    (dampedPositionOperator Ω τ hτ *
      (fixedProductWordSymbol ε a ha t l ht hl r hr w).operator volume)) = _
  rw [← mul_assoc, fixedProductMarkedRetainedSymbol_mul_unmarked_operator]
  rfl

theorem fixedRetainedMarkedDamped_bounds (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H)
    (z : FixedProductRetainedPowers) (w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    ProfileRelativeHeatBound Ω hfinite τ .damped
      (fixedRetainedMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr R k H z w τ hτ)
      (fixedProductMarkGain ε k H)
      (fixedRetainedMarkedDampedSquareConstant ε a ha δ T k z w)
      (fixedRetainedMarkedDampedTraceConstant ε a ha δ T k z w) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalFixedRetainedProduct ε ha ht hl r hr R z
  have hg := contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j
  have hsf := physicalFixedRetainedProduct_supported ε ha t l r R z
  have hsg := physicalFixedProduct_supported ε ha t l r w.m w.n w.j
  have hC := fixedRetainedEnvelopeConstant_nonneg ε ha hδ hT z
  have hD := fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j
  have hfc := physicalFixedRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R z
  have hgc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr w.m w.n w.j
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  cases k
  · have hCx : 0 ≤ 2 * fixedRetainedEnvelopeConstant ε a ha δ T z * highXMarkConstant ε T :=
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
      dsimp only [fixedProductMarkGain, fixedRetainedMarkedDampedSquareConstant,
        fixedProductMarkConstant, relativeHeatMass,
        PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) / 4 =
        -fullWeightExponent ε * H / 8 by ring]
      ring
    · convert htr using 1 <;> try rfl
      dsimp only [fixedProductMarkGain, fixedRetainedMarkedDampedTraceConstant,
        fixedProductMarkConstant, PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) / 4 =
        -fullWeightExponent ε * H / 8 by ring]
      ring
  · have hCg : 0 ≤ 2 * fixedRetainedEnvelopeConstant ε a ha δ T z * highGMarkConstant ε :=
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
      dsimp only [fixedProductMarkGain, fixedRetainedMarkedDampedSquareConstant,
        fixedProductMarkConstant, relativeHeatMass,
        PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
        -fullWeightExponent ε * H ^ 2 / 16 by ring]
      ring
    · convert htr using 1 <;> try rfl
      dsimp only [fixedProductMarkGain, fixedRetainedMarkedDampedTraceConstant,
        fixedProductMarkConstant, PositionKernelKind.amplitude, PositionKernelKind.degree]
      rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
        -fullWeightExponent ε * H ^ 2 / 16 by ring]
      ring

theorem frozenFixedProductDamped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let S := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
      v.m v.n v.j w.m w.n w.j τ hτ
    IsHilbertSchmidt S ∧ hilbertSchmidtNorm S ≤
      Real.sqrt (fixedProductPositionConstant ε a ha δ T v.m v.n v.j w.m w.n w.j 2) *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hhs : hilbertSchmidtSq
      (frozenFixedProductDampedOperator Ω ε a ha t l ht hl r hr v.m v.n v.j w.m w.n w.j τ hτ) ≤
        ENNReal.ofReal (fixedProductPositionConstant ε a ha δ T v.m v.n v.j w.m w.n w.j 2 *
          relativeHeatMass Ω hfinite) := by
    simpa only [frozenFixedProductDampedOperator, fixedProductPositionConstant,
      relativeHeatMass, mul_assoc] using
      supportedDampedOperator_heat_le Ω hfinite hpos hd hτ
        (contDiff_physicalFixedProduct ε ha ht hl r hr _ _ _)
        (contDiff_physicalFixedProduct ε ha ht hl r hr _ _ _)
        (physicalFixedProduct_supported ε ha t l r _ _ _)
        (physicalFixedProduct_supported ε ha t l r _ _ _)
        (fixedProductEnvelopeConstant_nonneg ε ha hδ hT v.m v.n v.j)
        (fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j)
        (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr v.m v.n v.j)
        (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr w.m w.n w.j)
        ht.le htT hp e he
  refine ⟨hhs.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (fixedProductPositionConstant_nonneg ε a ha δ T
    v.m v.n v.j w.m w.n w.j 2)]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (fixedProductPositionConstant_nonneg ε a ha δ T v.m v.n v.j w.m w.n w.j 2)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs

theorem fixedRetainedMarkedDamped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H)
    (z : FixedProductRetainedPowers) (w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let S := fixedRetainedMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
      R k H z w τ hτ
    IsHilbertSchmidt S ∧ hilbertSchmidtNorm S ≤
      Real.sqrt (fixedProductMarkGain ε k H) *
        Real.sqrt (fixedRetainedMarkedDampedSquareConstant ε a ha δ T k z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hhs := (fixedRetainedMarkedDamped_bounds Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hp r hr R k hH z w τ hτ).1
  simp only [PositionKernelKind.amplitude, one_pow, mul_one] at hhs
  have hC := fixedRetainedMarkedDampedSquareConstant_nonneg ε a ha δ T k z w
  have hη := (fixedProductMarkGain_pos ε k H).le
  refine ⟨hhs.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hη, Real.sq_sqrt hC]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg hη hC) (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs

end HighDimensionalNeumannPolya
