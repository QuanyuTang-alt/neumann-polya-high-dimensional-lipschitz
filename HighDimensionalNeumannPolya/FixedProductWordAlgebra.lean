module

public import HighDimensionalNeumannPolya.FixedProductProjectionWords
public import HighDimensionalNeumannPolya.FixedProductSingleTrace

/-! Exact multiplication of the literal supported weights in finite words. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def FixedProductPowers.combine (u v : FixedProductPowers) : FixedProductPowers :=
  ⟨u.m + v.m, u.n + v.n + 1, u.j + v.j⟩

def FixedProductPowers.withEndpoint (us : List FixedProductPowers) (z : FixedProductPowers) :
    FixedProductPowers :=
  us.foldr FixedProductPowers.combine z

theorem fixedProductWordSymbol_mul_symbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (u v : FixedProductPowers) (ξ : Point d) :
    (fixedProductWordSymbol ε a ha t l ht hl r hr u).symbol ξ *
        (fixedProductWordSymbol ε a ha t l ht hl r hr v).symbol ξ =
      (fixedProductWordSymbol ε a ha t l ht hl r hr (u.combine v)).symbol ξ := by
  simp only [fixedProductWordSymbol, frozenFixedProductBoundedSymbol_symbol,
    FixedProductPowers.combine, pow_add, Complex.ofReal_mul]
  ring

theorem fixedProductWordSymbol_product_endpoint_symbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List FixedProductPowers) (z : FixedProductPowers) (ξ : Point d) :
    (boundedSymbolProduct (us.map (fixedProductWordSymbol ε a ha t l ht hl r hr))).symbol ξ *
        (fixedProductWordSymbol ε a ha t l ht hl r hr z).symbol ξ =
      (fixedProductWordSymbol ε a ha t l ht hl r hr (FixedProductPowers.withEndpoint us z)).symbol ξ := by
  induction us with
  | nil => simp only [List.map_nil, boundedSymbolProduct, boundedSymbolOne,
      one_mul, FixedProductPowers.withEndpoint, List.foldr_nil]
  | cons u us ih =>
    simp only [List.map_cons, boundedSymbolProduct, boundedSymbolMul,
      FixedProductPowers.withEndpoint, List.foldr_cons]
    rw [mul_assoc, ih, fixedProductWordSymbol_mul_symbol]
    rfl

theorem fixedProductWordSymbol_product_endpoint_operator (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List FixedProductPowers) (z : FixedProductPowers) :
    (boundedSymbolProduct (us.map (fixedProductWordSymbol ε a ha t l ht hl r hr))).operator
        volume * (fixedProductWordSymbol ε a ha t l ht hl r hr z).operator volume =
      (fixedProductWordSymbol ε a ha t l ht hl r hr (FixedProductPowers.withEndpoint us z)).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact fixedProductWordSymbol_product_endpoint_symbol ε a ha t l ht hl r hr us z

theorem fixedProductWord_left_damped (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List FixedProductPowers) (z w : FixedProductPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    (boundedSymbolProduct (us.map (fixedProductWordSymbol ε a ha t l ht hl r hr))).operator
        volume * frozenFixedProductDampedOperator Ω ε a ha t l ht hl r hr
          z.m z.n z.j w.m w.n w.j τ hτ =
      frozenFixedProductDampedOperator Ω ε a ha t l ht hl r hr
        (FixedProductPowers.withEndpoint us z).m (FixedProductPowers.withEndpoint us z).n
          (FixedProductPowers.withEndpoint us z).j
          w.m w.n w.j τ hτ := by
  change _ * ((fixedProductWordSymbol ε a ha t l ht hl r hr z).operator volume *
      (dampedPositionOperator Ω τ hτ * (fixedProductWordSymbol ε a ha t l ht hl r hr w).operator
        volume)) = _
  rw [← mul_assoc, fixedProductWordSymbol_product_endpoint_operator]
  rfl

end HighDimensionalNeumannPolya
