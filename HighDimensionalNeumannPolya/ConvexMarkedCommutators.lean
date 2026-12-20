module

public import HighDimensionalNeumannPolya.ConvexOperatorDerivatives
public import HighDimensionalNeumannPolya.FixedRetainedMarkedWords

/-!
Actual marked commutators along the convex interpolation. Cutoff and
increment powers are retained under every merge. Their commutator
coefficients are independent of the radius and interpolation parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalConvexMarkedRetainedProduct (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (R s : ℝ) (k : FixedProductMarkKind) (H : ℝ) (z : ConvexRetainedPowers) : Point d → ℝ :=
  match k with
  | .highX => physicalHighXCutoff ε t H (physicalConvexRetainedProduct ε a t l r R s z)
  | .highG => physicalHighGCutoff ε H (physicalConvexRetainedProduct ε a t l r R s z)

theorem contDiff_physicalConvexMarkedRetainedProduct (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R s : ℝ) (k : FixedProductMarkKind) (H : ℝ) (z : ConvexRetainedPowers) :
    ContDiff ℝ 1 (physicalConvexMarkedRetainedProduct ε a t l r R s k H z) := by
  cases k
  · exact contDiff_physicalHighXCutoff t H (contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s z)
  · exact contDiff_physicalHighGCutoff H (contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s z)

theorem physicalConvexMarkedRetainedProduct_supported (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t l : ℝ) (r : Point d) (R s : ℝ) (k : FixedProductMarkKind)
    (H : ℝ) (z : ConvexRetainedPowers) :
    PhysicalSupported ε t (physicalConvexMarkedRetainedProduct ε a t l r R s k H z) := by
  cases k
  · exact (physicalConvexRetainedProduct_supported ε ha t l r R s z).highXCutoff H
  · exact (physicalConvexRetainedProduct_supported ε ha t l r R s z).highGCutoff H

def convexMarkedRetainedSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (t l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R s : ℝ) (k : FixedProductMarkKind) (H : ℝ) (z : ConvexRetainedPowers) :
    BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol
    (contDiff_physicalConvexMarkedRetainedProduct ε ha ht hl r hr R s k H z)
    (physicalConvexMarkedRetainedProduct_supported ε ha t l r R s k H z)

def convexRetainedMarkedHeatConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) *
    supportedPolynomialMassBound ε (z.powers.m + (z.powers.n + 1) + z.q + z.p + 1)
      (2 * convexRetainedEnvelopeConstant ε a ha δ T z * fixedProductMarkConstant ε T k) T

theorem convexRetainedMarkedHeatConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers) :
    0 ≤ convexRetainedMarkedHeatConstant ε a ha δ T k z :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg ε _ _ _)

def convexRetainedMarkedCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers) : ℝ :=
  Real.sqrt (convexRetainedMarkedHeatConstant ε a ha δ T k z)

theorem convexMarkedRetainedSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers) :
    IsHilbertSchmidt (positionCommutator Ω
      (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z)) ∧
      hilbertSchmidtNorm (positionCommutator Ω
        (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z)) ≤
          fixedProductMarkGain ε k H * convexRetainedMarkedCommutatorConstant ε a ha δ T k z *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s z
  have hsupp := physicalConvexRetainedProduct_supported ε ha t l r R s z
  have hC := convexRetainedEnvelopeConstant_nonneg ε ha hδ hT z
  have hc := physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 z
  have hheat : hilbertSchmidtSq (positionCommutator Ω
      (convexMarkedRetainedSymbol ε a ha t l ht hl r hr R s k H z)) ≤
      ENNReal.ofReal (fixedProductMarkGain ε k H ^ 2 *
        convexRetainedMarkedHeatConstant ε a ha δ T k z * relativeHeatMass Ω hfinite) := by
    cases k
    · simpa only [convexMarkedRetainedSymbol, physicalConvexMarkedRetainedProduct,
        fixedProductMarkGain_highX_sq, convexRetainedMarkedHeatConstant, fixedProductMarkConstant,
        relativeHeatMass, mul_assoc] using
          physicalHighXCutoffCommutator_heat_le Ω hfinite hpos hd hf hsupp hC hc ht.le htT hp H
    · simpa only [convexMarkedRetainedSymbol, physicalConvexMarkedRetainedProduct,
        fixedProductMarkGain_highG_sq, convexRetainedMarkedHeatConstant, fixedProductMarkConstant,
        relativeHeatMass, mul_assoc] using
          physicalHighGCutoffCommutator_heat_le Ω hfinite hpos hd hf hsupp hC hc ht.le htT hp hH
  have hCs := convexRetainedMarkedHeatConstant_nonneg ε a ha δ T k z
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨hheat.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (fixedProductMarkGain_pos ε k H).le (Real.sqrt_nonneg _))
  have h := hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (mul_nonneg (sq_nonneg _) hCs) hB) hheat
  simpa only [convexRetainedMarkedCommutatorConstant, mul_pow, Real.sq_sqrt hCs, mul_assoc] using h

def convexLowXLetter (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter
    (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr ⟨w, 1, 0⟩ (by norm_num))
    (Real.toNNReal (fixedProductLowXCommutatorConstant ε a ha δ T w))

theorem convexLowXLetter_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr w) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s ⟨w, 1, 0⟩
  have hsupp := physicalConvexRetainedProduct_supported ε ha t l r R s ⟨w, 1, 0⟩
  have hC := convexRetainedEnvelopeConstant_nonneg ε ha hδ hT ⟨w, 1, 0⟩
  have hc := physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 ⟨w, 1, 0⟩
  let m := convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr ⟨w, 1, 0⟩ (by norm_num)
  let n := supportedPolynomialBoundedSymbol hf hsupp
  have he : m.operator volume = n.operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (by intro ξ; rfl)
  have hec : positionCommutator Ω m = positionCommutator Ω n := by
    simp only [positionCommutator, he]
  have hheat := hsupp.commutator_heat_le Ω hfinite hpos hd hf hC hc ht.le htT hp
  have hC₂ := fixedProductTailHeatConstant_nonneg ε ha δ T w.m w.n w.j (highXMarkConstant ε T)
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  change hilbertSchmidtSq (positionCommutator Ω m) ≤ _
  rw [hec]
  rw [fixedProductLowXCommutatorConstant, Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hC₂]
  have hcoeff : convexRetainedEnvelopeConstant ε a ha δ T ⟨w, 1, 0⟩ =
      2 * fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j * highXMarkConstant ε T := by
    simp only [convexRetainedEnvelopeConstant, pow_one, pow_zero, mul_one]
    ring
  simpa only [fixedProductTailHeatConstant, hcoeff, Nat.add_zero,
    relativeHeatMass, mul_assoc] using hheat

theorem convexMarkedRetainedSymbol_mul_letter (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (k : FixedProductMarkKind)
    (H : ℝ) (z : ConvexRetainedPowers) (w : FixedProductPowers) :
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume *
        (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
          ⟨w, 1, 0⟩ (by norm_num)).operator volume =
      (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R s k H (z.advance w)).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  cases k <;> change
    (physicalConvexMarkedRetainedProduct ε a t l r R s _ H z (physicalMomentum ξ) : ℂ) *
      (physicalConvexRetainedProduct ε a t l r R s ⟨w, 1, 0⟩ (physicalMomentum ξ) : ℂ) =
        (physicalConvexMarkedRetainedProduct ε a t l r R s _ H (z.advance w)
          (physicalMomentum ξ) : ℂ)
  all_goals
    simp only [physicalConvexMarkedRetainedProduct, physicalHighXCutoff, physicalHighGCutoff,
      physicalConvexRetainedProduct, physicalConvexIncrementPower, physicalConvexLowXPower,
      physicalFixedProduct, ConvexRetainedPowers.advance, FixedProductPowers.combine, pow_add,
      pow_zero, pow_one, mul_one, Complex.ofReal_mul]
    ring

theorem convexDerivativeSymbol_marked_decomposition (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).operator volume =
      (4 : ℂ) • (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R s .highX (2 * (R - 1)) convexDerivativeQuadraticPowers).operator volume -
      (3 : ℂ) • (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R s .highX (2 * (R - 1)) convexDerivativeQuarticPowers).operator volume := by
  have h₄ := boundedSymbolRealScale_operator volume 4
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s .highX
      (2 * (R - 1)) convexDerivativeQuadraticPowers)
  have h₃ := boundedSymbolRealScale_operator volume 3
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s .highX
      (2 * (R - 1)) convexDerivativeQuarticPowers)
  simp only [Complex.ofReal_ofNat] at h₄ h₃
  rw [← h₄, ← h₃, ← boundedSymbolSub_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  dsimp only [convexDerivativeSymbol, boundedSymbolSub, boundedSymbolRealScale]
  have hquadratic := congrFun
    (physicalConvexRetainedProduct_increment_high_factor ε a t l r hR s
      convexDerivativeQuadraticPowers (by norm_num [convexDerivativeQuadraticPowers])) (physicalMomentum ξ)
  have hquartic := congrFun
    (physicalConvexRetainedProduct_increment_high_factor ε a t l r hR s
      convexDerivativeQuarticPowers (by norm_num [convexDerivativeQuarticPowers])) (physicalMomentum ξ)
  change (4 : ℂ) * (physicalConvexRetainedProduct ε a t l r R s convexDerivativeQuadraticPowers
      (physicalMomentum ξ) : ℂ) -
    (3 : ℂ) * (physicalConvexRetainedProduct ε a t l r R s convexDerivativeQuarticPowers
      (physicalMomentum ξ) : ℂ) = _
  rw [hquadratic, hquartic]
  rfl

end HighDimensionalNeumannPolya
