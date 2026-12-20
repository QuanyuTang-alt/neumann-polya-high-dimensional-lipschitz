module

public import HighDimensionalNeumannPolya.LowXCutoffMultiplier
public import HighDimensionalNeumannPolya.LowXReferenceSymbol

/-!
A global upper bound on the actual frozen radial variable. At each
fixed dimension every sufficiently large radial cutoff is exactly the
identity, including in the actual damped numerator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenRadialUpperBound (ε : ℝ≥0) (p t : ℝ) : ℝ :=
  p + t + 40 * ε + 400 * (ε : ℝ) ^ 2

theorem frozenXSymbol_le_global (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) :
    frozenXSymbol ε p t ξ ≤ frozenRadialUpperBound ε p t := by
  have h := regularization_le ε ξ
  have hs := sq_nonneg (‖physicalMomentum ξ‖ - 20 * (ε : ℝ))
  dsimp only [frozenXSymbol, frozenRadialUpperBound]
  nlinarith only [h, hs]

theorem lowXCutoffSymbol_operator_eq_one (ε : ℝ≥0) (t R : ℝ)
    (hR : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R) :
    (lowXCutoffSymbol (d := d) ε t R).operator volume = 1 := by
  rw [← boundedSymbolOne_operator volume]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  have hx := (frozenXSymbol_le_global ε ((d : ℝ) / 2) t ξ).trans hR
  change ((1 - Real.smoothTransition
    (physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) - R) : ℝ) : ℂ) = 1
  rw [physicalXSymbol_physicalMomentum,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]
  norm_num

theorem fixedProductLowXSymbol_eq_untruncated (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R)
    (z : FixedProductPowers) :
    (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator volume =
      (fixedProductWordSymbol ε a ha t l (hδ.trans_le hδt) hl r hr z).operator volume := by
  rw [fixedProductLowXSymbol_factor ε ha hδ hδt hl hR r hr z,
    lowXCutoffSymbol_operator_eq_one ε t R hbound, mul_one]

def fixedDampedNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductWordSymbol ε a ha t l ht hl r hr
  let U := (w fixedLowXRootPowers).operator volume
  threeWeightNumerator (positionProjection Ω) U
    ((w fixedLowXXRootPowers).operator volume)
    ((w fixedLowXSquarePowers).operator volume)
    (U * dampedPositionOperator Ω τ hτ * U)

def fixedClassicalValue (ε : ℝ≥0) (a t l : ℝ) (r ξ : Point d) : ℝ :=
  FrozenTrial.cutoffM a (frozenXSymbol ε ((d : ℝ) / 2) t ξ) *
    frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ 2

theorem fixedLowXDampedNumerator_eq_untruncated (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R) :
    fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ =
      fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ := by
  simp only [fixedLowXDampedNumerator, fixedProductLowXDampedOperator,
    fixedDampedNumerator,
    fixedProductLowXSymbol_eq_untruncated ε ha hδ hδt hl hR r hr hbound]

theorem fixedLowXClassicalValue_eq_fixed (ε : ℝ≥0) (a t l R : ℝ)
    (r ξ : Point d) (hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R) :
    fixedLowXClassicalValue ε a t l R r ξ = fixedClassicalValue ε a t l r ξ :=
  fixedLowXClassicalValue_eq_untruncated ε a t l R r ξ
    ((frozenXSymbol_le_global ε ((d : ℝ) / 2) t ξ).trans hbound)

end HighDimensionalNeumannPolya
