module

public import HighDimensionalNeumannPolya.PhysicalRetainedPowers
public import HighDimensionalNeumannPolya.RawRetainedRadialNumerator

/-! Exact multiplication of two original retained coefficients. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def FixedProductRetainedPowers.combine (z w : FixedProductRetainedPowers) :
    FixedProductRetainedPowers :=
  ⟨z.powers.combine w.powers, z.q + w.q⟩

theorem physicalFixedRetainedProduct_mul (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (R : ℝ) (z w : FixedProductRetainedPowers) (y : Point d) :
    physicalFixedRetainedProduct ε a t l r R z y *
        physicalFixedRetainedProduct ε a t l r R w y =
      physicalFixedRetainedProduct ε a t l r R (z.combine w) y := by
  simp only [physicalFixedRetainedProduct, physicalLowXPower, physicalFixedProduct,
    FixedProductRetainedPowers.combine, FixedProductPowers.combine, pow_add]
  ring

def physicalRetainedPowerSymbol (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (z : FixedProductRetainedPowers) : BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol
    (contDiff_physicalFixedRetainedProduct ε ha ht hl r hr R z)
    (physicalFixedRetainedProduct_supported ε ha t l r R z)

theorem physicalRetainedPowerSymbol_mul (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (z w : FixedProductRetainedPowers) (ξ : Point d) :
    (physicalRetainedPowerSymbol ε ha ht hl r hr R (z.combine w)).symbol ξ =
      (physicalRetainedPowerSymbol ε ha ht hl r hr R z).symbol ξ *
        (physicalRetainedPowerSymbol ε ha ht hl r hr R w).symbol ξ := by
  change (physicalFixedRetainedProduct ε a t l r R (z.combine w)
      (physicalMomentum ξ) : ℂ) = _ * _
  rw [← physicalFixedRetainedProduct_mul, Complex.ofReal_mul]
  rfl

theorem physicalRetainedPowerSymbol_operator_mul (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (z w : FixedProductRetainedPowers) :
    (physicalRetainedPowerSymbol ε ha ht hl r hr R (z.combine w)).operator volume =
      (physicalRetainedPowerSymbol ε ha ht hl r hr R z).operator volume *
        (physicalRetainedPowerSymbol ε ha ht hl r hr R w).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact physicalRetainedPowerSymbol_mul ε ha ht hl r hr R z w

theorem physicalRetainedPowerSymbol_oneCutoff (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) :
    (physicalRetainedPowerSymbol ε ha (hδ.trans_le hδt) hl r hr R ⟨z, 1⟩).operator volume =
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [physicalRetainedPowerSymbol, supportedPolynomialBoundedSymbol,
    fixedProductLowXSymbol, physicalRealSymbol, physicalFixedRetainedProduct, physicalLowXPower,
    physicalLowXCutoff, pow_one]

theorem physicalRetainedPowerSymbol_oneCutoff_value (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) (ξ : Point d) :
    (physicalRetainedPowerSymbol ε ha (hδ.trans_le hδt) hl r hr R ⟨z, 1⟩).symbol ξ =
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).symbol ξ := by
  simp only [physicalRetainedPowerSymbol, supportedPolynomialBoundedSymbol,
    fixedProductLowXSymbol, physicalRealSymbol, physicalFixedRetainedProduct,
    physicalLowXPower, physicalLowXCutoff, pow_one]

theorem retainedNumeratorProfile_mul (a R : ℝ) (z w : FixedProductRetainedPowers)
    (x : ℝ) :
    retainedNumeratorProfile a R (z.combine w) x =
      retainedNumeratorProfile a R z x * retainedNumeratorProfile a R w x := by
  simp only [retainedNumeratorProfile, FixedProductRetainedPowers.combine,
    FixedProductPowers.combine, pow_add]
  ring

structure PositiveRetainedPowers where
  powers : FixedProductRetainedPowers
  positiveCutoff : 0 < powers.q

def PositiveRetainedPowers.combine (z w : PositiveRetainedPowers) : PositiveRetainedPowers :=
  ⟨z.powers.combine w.powers, Nat.add_pos_left z.positiveCutoff _⟩

def PositiveRetainedPowers.physicalSymbol (z : PositiveRetainedPowers) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ) :
    BoundedSymbol (Point d) :=
  physicalRetainedPowerSymbol ε ha ht hl r hr R z.powers

def PositiveRetainedPowers.radialProfile (z : PositiveRetainedPowers)
    {a : ℝ} (ha : 0 < a) (R : ℝ) : CompactRadialProfile :=
  rawRetainedRadialProfile ha R z.powers z.positiveCutoff

theorem PositiveRetainedPowers.radialSymbol_mul (z w : PositiveRetainedPowers)
    {a : ℝ} (ha : 0 < a) (R v : ℝ) (ξ : Point d) :
    (((z.combine w).radialProfile ha R).symbol v).symbol ξ =
      ((z.radialProfile ha R).symbol v).symbol ξ *
        ((w.radialProfile ha R).symbol v).symbol ξ := by
  change (retainedNumeratorProfile a R (z.powers.combine w.powers) (shellX d v ξ) : ℂ) = _
  rw [retainedNumeratorProfile_mul, Complex.ofReal_mul]
  rfl

theorem PositiveRetainedPowers.radialOperator_mul (z w : PositiveRetainedPowers)
    {a : ℝ} (ha : 0 < a) (R v : ℝ) :
    (((z.combine w).radialProfile ha R).symbol v).operator (volume : Measure (Point d)) =
      ((z.radialProfile ha R).symbol v).operator volume *
        ((w.radialProfile ha R).symbol v).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact PositiveRetainedPowers.radialSymbol_mul z w ha R v

end HighDimensionalNeumannPolya
