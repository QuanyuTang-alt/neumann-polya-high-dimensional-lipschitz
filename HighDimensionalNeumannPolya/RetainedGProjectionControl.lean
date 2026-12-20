module

public import HighDimensionalNeumannPolya.PhysicalRetainedGPowers
public import HighDimensionalNeumannPolya.PrefixMixedTrace

/-!
Dimension-independent bounds and heat controls for every merged retained
coefficient. An additional high-g mark keeps its actual exponential gain
even when the inverse denominator has degree zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGHeatConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) *
    supportedPolynomialMassBound ε z.degree (retainedGEnvelopeConstant ε a ha δ T z) T

theorem retainedGHeatConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : 0 ≤ retainedGHeatConstant ε a ha δ T z :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg ε _ _ _)

def retainedGCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  Real.sqrt (retainedGHeatConstant ε a ha δ T z)

def retainedGMarkedHeatConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound ε (z.degree + 1)
    (2 * retainedGEnvelopeConstant ε a ha δ T z * highGMarkConstant ε) T

theorem retainedGMarkedHeatConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : 0 ≤ retainedGMarkedHeatConstant ε a ha δ T z :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg ε _ _ _)

def retainedGMarkedCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  Real.sqrt (retainedGMarkedHeatConstant ε a ha δ T z)

structure PositiveRetainedGPowers where
  powers : RetainedGPowers
  positiveCutoff : 0 < powers.retained.q

def RetainedGPowers.advance (z : RetainedGPowers) (w : PositiveRetainedGPowers) :
    RetainedGPowers := z.combine w.powers

variable {d : ℕ}

def retainedGProjectionLetter (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G : ℝ) (z : PositiveRetainedGPowers) : ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter
    (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G z.powers z.positiveCutoff)
    (Real.toNNReal (retainedGCommutatorConstant ε a ha δ T z.powers))

theorem retainedGProjectionLetter_bound (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G : ℝ) (z : PositiveRetainedGPowers) :
    ((retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G z).bound : ℝ) =
      fixedProductLowXBound δ R z.powers.retained.powers := rfl

theorem retainedGProjectionLetter_commutatorBound (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G : ℝ) (z : PositiveRetainedGPowers) :
    ((retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G z).commutatorBound : ℝ) =
      retainedGCommutatorConstant ε a ha δ T z.powers :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

theorem retainedGProjectionLetter_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : PositiveRetainedGPowers) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G z) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hf := contDiff_physicalRetainedGPower ε ha ht hl r hr R G z.powers
  have hs := physicalRetainedGPower_supported ε ha t l r R G z.powers
  let s := supportedPolynomialBoundedSymbol hf hs
  let m := retainedGPowerSymbol ε ha hδ hδt hl hR r hr G z.powers z.positiveCutoff
  have he : m.operator volume = s.operator volume :=
    m.operator_eq_of_symbol_eq volume s (by intro ξ; rfl)
  have hec : positionCommutator Ω m = positionCommutator Ω s := by
    simp only [positionCommutator, he]
  have hheat := hs.commutator_heat_le Ω hfinite hpos hd hf
    (retainedGEnvelopeConstant_nonneg ε ha hδ (ht.le.trans htT) z.powers)
    (physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G z.powers)
    ht.le htT hp
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  change hilbertSchmidtSq (positionCommutator Ω m) ≤ _
  rw [hec]
  rw [retainedGCommutatorConstant, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Real.sq_sqrt (retainedGHeatConstant_nonneg ε a ha δ T z.powers)]
  simpa only [retainedGHeatConstant, relativeHeatMass, mul_assoc, s] using hheat

theorem retainedGMarkedSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers) :
    IsHilbertSchmidt (positionCommutator Ω
      (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z)) ∧
      hilbertSchmidtNorm (positionCommutator Ω
        (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z)) ≤
          fixedProductMarkGain ε .highG H *
            retainedGMarkedCommutatorConstant ε a ha δ T z *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hheat : hilbertSchmidtSq (positionCommutator Ω
      (retainedGMarkedSymbol ε ha ht hl r hr R G H z)) ≤
        ENNReal.ofReal (fixedProductMarkGain ε .highG H ^ 2 *
          retainedGMarkedHeatConstant ε a ha δ T z * relativeHeatMass Ω hfinite) := by
    simpa only [retainedGMarkedSymbol, fixedProductMarkGain_highG_sq,
      retainedGMarkedHeatConstant, relativeHeatMass, mul_assoc] using
      physicalHighGCutoffCommutator_heat_le Ω hfinite hpos hd
        (contDiff_physicalRetainedGPower ε ha ht hl r hr R G z)
        (physicalRetainedGPower_supported ε ha t l r R G z)
        (retainedGEnvelopeConstant_nonneg ε ha hδ (ht.le.trans htT) z)
        (physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G z) ht.le htT hp hH
  have hC := retainedGMarkedHeatConstant_nonneg ε a ha δ T z
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨hheat.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (fixedProductMarkGain_pos ε .highG H).le (Real.sqrt_nonneg _))
  have h := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (sq_nonneg _) hC) hB) hheat
  simpa only [retainedGMarkedCommutatorConstant, mul_pow, Real.sq_sqrt hC, mul_assoc] using h

end HighDimensionalNeumannPolya
