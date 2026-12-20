module

public import HighDimensionalNeumannPolya.FixedProductLowXWords

/-!
Repeated retained-X cutoffs in an actual distinguished prefix.
Each merge introduces one further cutoff power. All polynomial control
constants below are independent of both cutoff thresholds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalLowXPower (ε : ℝ≥0) (t R : ℝ) (q : ℕ)
    (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * (1 - physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) R y) ^ q

theorem physicalLowXPower_zero (ε : ℝ≥0) (t R : ℝ) (f : Point d → ℝ) :
    physicalLowXPower ε t R 0 f = f := by
  funext y
  simp only [physicalLowXPower, pow_zero, mul_one]

theorem physicalLowXPower_succ (ε : ℝ≥0) (t R : ℝ) (q : ℕ) (f : Point d → ℝ) :
    physicalLowXPower ε t R (q + 1) f =
      physicalLowXCutoff ε t R (physicalLowXPower ε t R q f) := by
  funext y
  simp only [physicalLowXPower, physicalLowXCutoff, pow_succ, mul_assoc]

theorem contDiff_physicalLowXPower {ε : ℝ≥0} (t R : ℝ) (q : ℕ)
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (physicalLowXPower ε t R q f) :=
  hf.mul ((contDiff_const.sub
    (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R)).pow q)

theorem PhysicalSupported.lowXPower {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (R : ℝ) (q : ℕ) :
    PhysicalSupported ε t (physicalLowXPower ε t R q f) := hs.mul_right _

theorem PhysicalPolynomialControl.lowXPower {ε : ℝ≥0} {t T C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (hT : 0 ≤ T) (htT : t ≤ T)
    (R : ℝ) (q : ℕ) :
    PhysicalPolynomialControl ε t (N + q) (C * (2 * highXMarkConstant ε T) ^ q)
      (physicalLowXPower ε t R q f) := by
  induction q with
  | zero => simpa only [physicalLowXPower_zero, Nat.add_zero, pow_zero, mul_one] using hc
  | succ q ih =>
    rw [physicalLowXPower_succ]
    have hCq : 0 ≤ C * (2 * highXMarkConstant ε T) ^ q :=
      mul_nonneg hC (pow_nonneg (mul_nonneg (by norm_num) (highXMarkConstant_nonneg ε hT)) q)
    convert ih.lowXCutoff (contDiff_physicalLowXPower t R q hf) hCq hT htT R using 1
    rw [pow_succ]
    ring

structure FixedProductRetainedPowers where
  powers : FixedProductPowers
  q : ℕ

def FixedProductRetainedPowers.advance (z : FixedProductRetainedPowers)
    (u : FixedProductPowers) : FixedProductRetainedPowers :=
  ⟨z.powers.combine u, z.q + 1⟩

def physicalFixedRetainedProduct (ε : ℝ≥0) (a t l : ℝ) (r : Point d) (R : ℝ)
    (z : FixedProductRetainedPowers) : Point d → ℝ :=
  physicalLowXPower ε t R z.q
    (physicalFixedProduct ε a t l r z.powers.m z.powers.n z.powers.j)

def fixedRetainedEnvelopeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : FixedProductRetainedPowers) : ℝ :=
  fixedProductEnvelopeConstant ε a ha δ T z.powers.m z.powers.n z.powers.j *
    (2 * highXMarkConstant ε T) ^ z.q

theorem fixedRetainedEnvelopeConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (z : FixedProductRetainedPowers) :
    0 ≤ fixedRetainedEnvelopeConstant ε a ha δ T z :=
  mul_nonneg (fixedProductEnvelopeConstant_nonneg ε ha hδ hT _ _ _)
    (pow_nonneg (mul_nonneg (by norm_num) (highXMarkConstant_nonneg ε hT)) _)

theorem contDiff_physicalFixedRetainedProduct (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (z : FixedProductRetainedPowers) :
    ContDiff ℝ 1 (physicalFixedRetainedProduct ε a t l r R z) :=
  contDiff_physicalLowXPower t R z.q (contDiff_physicalFixedProduct ε ha ht hl r hr _ _ _)

theorem physicalFixedRetainedProduct_supported (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t l : ℝ) (r : Point d) (R : ℝ) (z : FixedProductRetainedPowers) :
    PhysicalSupported ε t (physicalFixedRetainedProduct ε a t l r R z) :=
  (physicalFixedProduct_supported ε ha t l r _ _ _).lowXPower R z.q

theorem physicalFixedRetainedProduct_control (hd : 4 ≤ d) (ε : ℝ≥0) {a δ t l T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (z : FixedProductRetainedPowers) :
    PhysicalPolynomialControl ε t (z.powers.m + (z.powers.n + 1) + z.q)
      (fixedRetainedEnvelopeConstant ε a ha δ T z)
        (physicalFixedRetainedProduct ε a t l r R z) :=
  (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr _ _ _).lowXPower
    (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr _ _ _)
    (fixedProductEnvelopeConstant_nonneg ε ha hδ ((hδ.le.trans hδt).trans htT) _ _ _)
      ((hδ.le.trans hδt).trans htT) htT R z.q

def physicalMarkedRetainedProduct (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (R : ℝ) (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers) :
    Point d → ℝ :=
  match k with
  | .highX => physicalHighXCutoff ε t H (physicalFixedRetainedProduct ε a t l r R z)
  | .highG => physicalHighGCutoff ε H (physicalFixedRetainedProduct ε a t l r R z)

theorem contDiff_physicalMarkedRetainedProduct (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers) :
    ContDiff ℝ 1 (physicalMarkedRetainedProduct ε a t l r R k H z) := by
  cases k
  · exact contDiff_physicalHighXCutoff t H
      (contDiff_physicalFixedRetainedProduct ε ha ht hl r hr R z)
  · exact contDiff_physicalHighGCutoff H
      (contDiff_physicalFixedRetainedProduct ε ha ht hl r hr R z)

theorem physicalMarkedRetainedProduct_supported (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t l : ℝ) (r : Point d) (R : ℝ) (k : FixedProductMarkKind) (H : ℝ)
    (z : FixedProductRetainedPowers) :
    PhysicalSupported ε t (physicalMarkedRetainedProduct ε a t l r R k H z) := by
  cases k
  · exact (physicalFixedRetainedProduct_supported ε ha t l r R z).highXCutoff H
  · exact (physicalFixedRetainedProduct_supported ε ha t l r R z).highGCutoff H

def fixedProductMarkedRetainedSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers) :
    BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol
    (contDiff_physicalMarkedRetainedProduct ε ha ht hl r hr R k H z)
    (physicalMarkedRetainedProduct_supported ε ha t l r R k H z)

theorem fixedProductMarkedRetainedSymbol_mul_low_symbol (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers)
    (u : FixedProductPowers) (ξ : Point d) :
    (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z).symbol ξ *
        (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr u).symbol ξ =
      (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R k H (z.advance u)).symbol ξ := by
  cases k <;> change
    (physicalMarkedRetainedProduct ε a t l r R _ H z (physicalMomentum ξ) : ℂ) *
      (physicalLowXCutoff ε t R (physicalFixedProduct ε a t l r u.m u.n u.j)
        (physicalMomentum ξ) : ℂ) =
      (physicalMarkedRetainedProduct ε a t l r R _ H (z.advance u) (physicalMomentum ξ) : ℂ)
  all_goals
    simp only [physicalMarkedRetainedProduct, physicalHighXCutoff, physicalHighGCutoff,
      physicalFixedRetainedProduct, physicalLowXPower, physicalLowXCutoff,
      physicalFixedProduct, FixedProductRetainedPowers.advance, FixedProductPowers.combine,
      pow_add, pow_one, Complex.ofReal_mul]
    ring

theorem fixedProductMarkedRetainedSymbol_mul_low_operator (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers)
    (u : FixedProductPowers) :
    (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z).operator
        volume * (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr u).operator volume =
      (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R k H (z.advance u)).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact fixedProductMarkedRetainedSymbol_mul_low_symbol ε ha hδ hδt hl hR r hr k H z u

def fixedRetainedMarkedHeatConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) *
    supportedPolynomialMassBound ε (z.powers.m + (z.powers.n + 1) + z.q + 1)
      (2 * fixedRetainedEnvelopeConstant ε a ha δ T z * fixedProductMarkConstant ε T k) T

theorem fixedRetainedMarkedHeatConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers) :
    0 ≤ fixedRetainedMarkedHeatConstant ε a ha δ T k z :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
      (supportedPolynomialMassBound_nonneg ε _ _ _)

def fixedRetainedMarkedCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers) : ℝ :=
  Real.sqrt (fixedRetainedMarkedHeatConstant ε a ha δ T k z)

theorem fixedProductMarkedRetainedSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H)
    (z : FixedProductRetainedPowers) :
    IsHilbertSchmidt (positionCommutator Ω
      (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z)) ∧
      hilbertSchmidtNorm (positionCommutator Ω
        (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z)) ≤
          fixedProductMarkGain ε k H *
            fixedRetainedMarkedCommutatorConstant ε a ha δ T k z *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalFixedRetainedProduct ε ha ht hl r hr R z
  have hs := physicalFixedRetainedProduct_supported ε ha t l r R z
  have hC := fixedRetainedEnvelopeConstant_nonneg ε ha hδ hT z
  have hc := physicalFixedRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R z
  have hheat : hilbertSchmidtSq (positionCommutator Ω
      (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R k H z)) ≤
        ENNReal.ofReal (fixedProductMarkGain ε k H ^ 2 *
          fixedRetainedMarkedHeatConstant ε a ha δ T k z * relativeHeatMass Ω hfinite) := by
    cases k
    · simpa only [fixedProductMarkedRetainedSymbol, physicalMarkedRetainedProduct,
        fixedProductMarkGain_highX_sq, fixedRetainedMarkedHeatConstant,
        fixedProductMarkConstant, relativeHeatMass, mul_assoc] using
        physicalHighXCutoffCommutator_heat_le Ω hfinite hpos hd hf hs hC hc ht.le htT hp H
    · simpa only [fixedProductMarkedRetainedSymbol, physicalMarkedRetainedProduct,
        fixedProductMarkGain_highG_sq, fixedRetainedMarkedHeatConstant,
        fixedProductMarkConstant, relativeHeatMass, mul_assoc] using
        physicalHighGCutoffCommutator_heat_le Ω hfinite hpos hd hf hs hC hc ht.le htT hp hH
  have hCs := fixedRetainedMarkedHeatConstant_nonneg ε a ha δ T k z
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨hheat.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (fixedProductMarkGain_pos ε k H).le (Real.sqrt_nonneg _))
  have h := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (sq_nonneg _) hCs) hB) hheat
  simpa only [fixedRetainedMarkedCommutatorConstant, mul_pow, Real.sq_sqrt hCs, mul_assoc] using h

end HighDimensionalNeumannPolya
