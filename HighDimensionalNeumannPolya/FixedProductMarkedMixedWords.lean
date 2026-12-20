module

public import HighDimensionalNeumannPolya.FixedProductMarkedWords
public import HighDimensionalNeumannPolya.FixedProductMarkedProfiles
public import HighDimensionalNeumannPolya.PrefixMixedTrace

/-!
Actual marked fixed-product words meeting one damped position factor.
Literal endpoint multiplication identifies the collapsed trace; its
bound comes from the supported kernel estimate, without a trace premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedProductMarkedDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (R : ℝ) (z w : FixedProductPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  match k with
  | .highX => frozenFixedProductHighXProfile Ω ε a ha t l ht hl r hr
      z.m z.n z.j w.m w.n w.j τ hτ .damped R
  | .highG => frozenFixedProductHighGProfile Ω ε a ha t l ht hl r hr
      z.m z.n z.j w.m w.n w.j τ hτ .damped R

def fixedProductMarkedDampedTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z w : FixedProductPowers) : ℝ :=
  fixedProductMarkedProfileTraceConstant ε a ha δ T z.m z.n z.j w.m w.n w.j
    (fixedProductMarkConstant ε T k) .damped

theorem fixedProductMarkedSymbol_left_damped (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (R : ℝ) (z v w : FixedProductPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R z).operator volume *
        frozenFixedProductDampedOperator Ω ε a ha t l ht hl r hr
          v.m v.n v.j w.m w.n w.j τ hτ =
      fixedProductMarkedDampedOperator Ω ε a ha t l ht hl r hr k R (z.combine v) w τ hτ := by
  change _ * ((fixedProductWordSymbol ε a ha t l ht hl r hr v).operator volume *
    (dampedPositionOperator Ω τ hτ *
      (fixedProductWordSymbol ε a ha t l ht hl r hr w).operator volume)) = _
  rw [← mul_assoc, fixedProductMarkedSymbol_mul_operator]
  cases k <;> rfl

theorem fixedProductMarkedDamped_projection_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {R : ℝ} (hR : 0 ≤ R) (z w : FixedProductPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    IsTraceClass (positionProjection Ω *
      fixedProductMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr k R z w τ hτ) ∧
      ‖operatorTrace (positionProjection Ω *
        fixedProductMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr k R z w τ hτ)‖ ≤
          fixedProductMarkGain ε k R *
            fixedProductMarkedDampedTraceConstant ε a ha δ T k z w *
              relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j
  have hg := contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j
  have hsf := physicalFixedProduct_supported ε ha t l r z.m z.n z.j
  have hsg := physicalFixedProduct_supported ε ha t l r w.m w.n w.j
  have hC := fixedProductEnvelopeConstant_nonneg ε ha hδ hT z.m z.n z.j
  have hD := fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j
  have hfc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr z.m z.n z.j
  have hgc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr w.m w.n w.j
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  cases k
  · have hCx : 0 ≤ 2 * fixedProductEnvelopeConstant ε a ha δ T z.m z.n z.j *
        highXMarkConstant ε T :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highXMarkConstant_nonneg ε hT)
    have hhs := supportedProfileOperator_highX_heat_le Ω hfinite hpos hd hτ
      (contDiff_physicalHighXCutoff t R hf) hg (hsf.highXCutoff R) hsg
      (physicalHighXCutoff_lowerSupported ε t R _) hCx hD
      (hfc.highXCutoff hf hC hT htT R) hgc ht.le htT hp e he .damped
    have htr := supportedProfile_projection_trace_highX_le Ω hfinite hpos hd hτ
      (contDiff_physicalHighXCutoff t R hf) hg (hsf.highXCutoff R) hsg
      (physicalHighXCutoff_lowerSupported ε t R _) hCx hD
      (hfc.highXCutoff hf hC hT htT R) hgc ht.le htT hp e he .damped
    refine ⟨(supportedProfile_projection_trace_kernel Ω hfinite hτ
      (contDiff_physicalHighXCutoff t R hf) hg (hsf.highXCutoff R) hsg .damped
      (hhs.trans_lt ENNReal.ofReal_lt_top)).1, ?_⟩
    convert htr using 1 <;> try rfl
    dsimp only [fixedProductMarkGain, fixedProductMarkedDampedTraceConstant,
      fixedProductMarkedProfileTraceConstant, fixedProductMarkConstant,
      PositionKernelKind.amplitude, PositionKernelKind.degree]
    rw [show -fullWeightExponent ε * (R / 2) / 4 =
      -fullWeightExponent ε * R / 8 by ring]
    ring
  · have hCg : 0 ≤ 2 * fixedProductEnvelopeConstant ε a ha δ T z.m z.n z.j *
        highGMarkConstant ε :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highGMarkConstant_nonneg ε)
    have hhs := supportedProfileOperator_highG_heat_le Ω hfinite hpos hd hτ
      (contDiff_physicalHighGCutoff R hf) hg (hsf.highGCutoff R) hsg
      (physicalHighGCutoff_lowerSupported ε R _) (div_nonneg hR (by norm_num))
      hCg hD (hfc.highGCutoff hf hC R) hgc ht.le htT hp e he .damped
    have htr := supportedProfile_projection_trace_highG_le Ω hfinite hpos hd hτ
      (contDiff_physicalHighGCutoff R hf) hg (hsf.highGCutoff R) hsg
      (physicalHighGCutoff_lowerSupported ε R _) (div_nonneg hR (by norm_num))
      hCg hD (hfc.highGCutoff hf hC R) hgc ht.le htT hp e he .damped
    refine ⟨(supportedProfile_projection_trace_kernel Ω hfinite hτ
      (contDiff_physicalHighGCutoff R hf) hg (hsf.highGCutoff R) hsg .damped
      (hhs.trans_lt ENNReal.ofReal_lt_top)).1, ?_⟩
    convert htr using 1 <;> try rfl
    dsimp only [fixedProductMarkGain, fixedProductMarkedDampedTraceConstant,
      fixedProductMarkedProfileTraceConstant, fixedProductMarkConstant,
      PositionKernelKind.amplitude, PositionKernelKind.degree]
    rw [show -fullWeightExponent ε * (R / 2) ^ 2 / 4 =
      -fullWeightExponent ε * R ^ 2 / 16 by ring]
    ring

theorem fixedProductMarkedDampedWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {R : ℝ} (hR : 0 ≤ R)
    (z : FixedProductPowers) (us : List FixedProductPowers) (v w : FixedProductPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let letter := fixedProductWordLetter ε a ha δ T t l (hδ.trans_le hδt) hl r hr
    let M := (fixedProductMarkedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr k R z).operator volume
    let C := fixedProductMarkedCommutatorConstant ε a ha δ T k
    let S := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
      v.m v.n v.j w.m w.n w.j τ hτ
    let s := Real.sqrt (fixedProductPositionConstant ε a ha δ T v.m v.n v.j w.m w.n w.j 2)
    let final := us.foldl FixedProductPowers.combine z
    IsTraceClass ((P * M * projectionWord P (us.map letter)) * S) ∧
      ‖operatorTrace ((P * M * projectionWord P (us.map letter)) * S)‖ ≤
        fixedProductMarkGain ε k R *
          (s * (prefixHilbertSchmidtBudget FixedProductPowers.combine C letter z us + C final) +
            fixedProductMarkedDampedTraceConstant ε a ha δ T k (final.combine v) w) *
              relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let P := positionProjection Ω
  let letter := fixedProductWordLetter ε a ha δ T t l ht hl r hr
  let M (s : FixedProductPowers) :=
    (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R s).operator volume
  let C := fixedProductMarkedCommutatorConstant ε a ha δ T k
  let S := frozenFixedProductDampedOperator Ω ε a ha t l ht hl r hr
    v.m v.n v.j w.m w.n w.j τ hτ
  let final := us.foldl FixedProductPowers.combine z
  have hmerge (s u : FixedProductPowers) (_hu : u ∈ us) :
      M (s.combine u) = M s * (letter u).operator :=
    (fixedProductMarkedSymbol_mul_operator ε a ha t l ht hl r hr k R s u).symm
  have hmarked (s : FixedProductPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε k R * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    fixedProductMarkedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hp0 r hr k hR s
  have hc (u : FixedProductPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    fixedProductWordLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hp0 r hr u
  have hf := contDiff_physicalFixedProduct ε ha ht hl r hr v.m v.n v.j
  have hg := contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j
  have hsf := physicalFixedProduct_supported ε ha t l r v.m v.n v.j
  have hsg := physicalFixedProduct_supported ε ha t l r w.m w.n w.j
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hhs : hilbertSchmidtSq S ≤ ENNReal.ofReal
      (fixedProductPositionConstant ε a ha δ T v.m v.n v.j w.m w.n w.j 2 *
        relativeHeatMass Ω hfinite) := by
    simpa only [S, frozenFixedProductDampedOperator, fixedProductPositionConstant,
      relativeHeatMass, mul_assoc] using
      supportedDampedOperator_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg
        (fixedProductEnvelopeConstant_nonneg ε ha hδ hT v.m v.n v.j)
        (fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j)
        (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr v.m v.n v.j)
        (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr w.m w.n w.j)
        ht.le htT hp e he
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hnS := hilbertSchmidtNorm_le_scale_sqrt (Real.sqrt_nonneg _)
    (by
      rw [Real.sq_sqrt (fixedProductPositionConstant_nonneg ε a ha δ T
        v.m v.n v.j w.m w.n w.j 2)]
      exact hilbertSchmidtNorm_sq_le_of_bound
        (mul_nonneg (fixedProductPositionConstant_nonneg ε a ha δ T
          v.m v.n v.j w.m w.n w.j 2) hB) hhs)
  have hefree : M z * projectionFreeProduct (us.map letter) =
      M final := projectionPrefix_freeProduct M FixedProductPowers.combine letter us hmerge z
  have heS : P * (M z * projectionFreeProduct (us.map letter)) * S =
      P * fixedProductMarkedDampedOperator Ω ε a ha t l ht hl r hr k R
        (final.combine v) w τ hτ := by
    rw [hefree, mul_assoc]
    exact congrArg (P * ·)
      (fixedProductMarkedSymbol_left_damped Ω ε a ha t l ht hl r hr k R final v w τ hτ)
  have hsingle := fixedProductMarkedDamped_projection_trace_le Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp r hr k hR (final.combine v) w τ hτ
  exact onePositionFactor_prefix_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB (fixedProductMarkGain_pos ε k R).le
    M FixedProductPowers.combine C
    (fixedProductMarkedCommutatorConstant_nonneg ε a ha δ T k)
    letter us hmerge hmarked hc z S (hhs.trans_lt ENNReal.ofReal_lt_top) hnS
      (heS ▸ hsingle.1) (by rw [heS]; exact hsingle.2)

end HighDimensionalNeumannPolya
