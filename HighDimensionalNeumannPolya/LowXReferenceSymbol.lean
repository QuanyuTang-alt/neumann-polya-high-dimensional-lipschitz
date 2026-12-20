module

public import HighDimensionalNeumannPolya.LowXDampedComparison
public import HighDimensionalNeumannPolya.BoundedSymbolLinear
public import HighDimensionalNeumannPolya.MultiplierFunctionalCalculus

/-!
The free reference is a genuine scalar multiplier. Its retained value
contains two cutoff powers in the quadratic term and three in the
quartic term, exactly as in the truncated numerator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedLowXReferenceSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    BoundedSymbol (Point d) :=
  let w := fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr
  let u := w fixedLowXRootPowers
  let v := w fixedLowXXRootPowers
  let k := w fixedLowXSquarePowers
  boundedSymbolSub (boundedSymbolAdd (boundedSymbolMul v u) (boundedSymbolMul u v))
    (boundedSymbolMul (boundedSymbolMul u k) u)

theorem fixedLowXReferenceSymbol_operator (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr).operator volume =
      fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr := by
  simp only [fixedLowXReferenceSymbol, boundedSymbolSub_operator, boundedSymbolAdd_operator,
    boundedSymbolMul_operator, fixedLowXReference, threeWeightReference]

def fixedLowXClassicalValue (ε : ℝ≥0) (a t l R : ℝ) (r ξ : Point d) : ℝ :=
  let x := frozenXSymbol ε ((d : ℝ) / 2) t ξ
  let k := frozenRootSymbol ε a t ξ
  let i := frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ
  let ρ := 1 - Real.smoothTransition (x - R)
  2 * x * k ^ 2 * i ^ 2 * ρ ^ 2 - k ^ 4 * i ^ 2 * ρ ^ 3

theorem fixedLowXReferenceSymbol_value (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d) :
    (fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr).symbol ξ =
      (fixedLowXClassicalValue ε a t l R r ξ : ℂ) := by
  simp only [fixedLowXReferenceSymbol, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul,
    fixedProductLowXSymbol, physicalRealSymbol, physicalLowXCutoff, physicalFixedProduct,
    physicalHighMark, physicalXSymbol_physicalMomentum, physicalRootSymbol_physicalMomentum,
    physicalInverseSymbol_physicalMomentum, fixedLowXRootPowers, fixedLowXXRootPowers,
    fixedLowXSquarePowers, fixedLowXClassicalValue, pow_zero, pow_one]
  push_cast
  ring

theorem fixedLowXClassicalValue_eq_untruncated (ε : ℝ≥0) (a t l R : ℝ)
    (r ξ : Point d) (hx : frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ R) :
    fixedLowXClassicalValue ε a t l R r ξ =
      FrozenTrial.cutoffM a (frozenXSymbol ε ((d : ℝ) / 2) t ξ) *
        frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ 2 := by
  simp only [fixedLowXClassicalValue,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), sub_zero, one_pow, mul_one,
    frozenRootSymbol, FrozenTrial.cutoffM, FrozenTrial.cutoffH]
  ring

theorem fixedLowXReference_cfc_coeFn (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (f : ℂ → ℂ) (hf : Continuous f) (u : FreeL2 d) :
    cfc f (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr) u =ᵐ[volume]
      fun ξ => f (fixedLowXClassicalValue ε a t l R r ξ) * u ξ := by
  rw [← fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr]
  exact ((fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr).cfc_coeFn f hf u).trans
    (Filter.Eventually.of_forall fun ξ => by
      dsimp only
      rw [fixedLowXReferenceSymbol_value ε ha hδ hδt hl hR r hr ξ])

end HighDimensionalNeumannPolya
