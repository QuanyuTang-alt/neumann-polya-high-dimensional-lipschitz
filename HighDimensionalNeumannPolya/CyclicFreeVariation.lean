module

public import HighDimensionalNeumannPolya.ConvexOperatorDerivatives
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
The seven freely rotated derivative words have exactly the reference
variation. Commutation is verified in the actual multiplier algebra.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def cyclicFreeVariationSymbol (f u v k du dv dk : BoundedSymbol α) : BoundedSymbol α :=
  boundedSymbolSub
    (boundedSymbolAdd
      (boundedSymbolAdd
        (boundedSymbolAdd
          (boundedSymbolMul (boundedSymbolMul dv u) f)
          (boundedSymbolMul (boundedSymbolMul du f) v))
        (boundedSymbolMul (boundedSymbolMul du v) f))
      (boundedSymbolMul (boundedSymbolMul dv f) u))
    (boundedSymbolAdd
      (boundedSymbolAdd
        (boundedSymbolMul (boundedSymbolMul (boundedSymbolMul du k) u) f)
        (boundedSymbolMul (boundedSymbolMul (boundedSymbolMul dk u) f) u))
      (boundedSymbolMul (boundedSymbolMul (boundedSymbolMul du f) u) k))

theorem cyclicFreeVariationSymbol_operator (μ : Measure α)
    (f u v k du dv dk : BoundedSymbol α) :
    (cyclicFreeVariationSymbol f u v k du dv dk).operator μ =
      dv.operator μ * u.operator μ * f.operator μ +
        du.operator μ * f.operator μ * v.operator μ +
        du.operator μ * v.operator μ * f.operator μ +
        dv.operator μ * f.operator μ * u.operator μ -
        (du.operator μ * k.operator μ * u.operator μ * f.operator μ +
          dk.operator μ * u.operator μ * f.operator μ * u.operator μ +
          du.operator μ * f.operator μ * u.operator μ * k.operator μ) := by
  simp only [cyclicFreeVariationSymbol, boundedSymbolAdd_operator,
    boundedSymbolSub_operator, boundedSymbolMul_operator]

theorem cyclicFreeVariationSymbol_eq_reference (μ : Measure α)
    (f u v k du dv dk : BoundedSymbol α) :
    (cyclicFreeVariationSymbol f u v k du dv dk).operator μ =
      f.operator μ *
        threeWeightReferenceVariation (u.operator μ) (v.operator μ) (k.operator μ)
          (du.operator μ) (dv.operator μ) (dk.operator μ) := by
  let m := boundedSymbolSub
    (boundedSymbolAdd
      (boundedSymbolAdd
        (boundedSymbolAdd (boundedSymbolMul dv u) (boundedSymbolMul v du))
        (boundedSymbolMul du v))
      (boundedSymbolMul u dv))
    (boundedSymbolAdd
      (boundedSymbolAdd (boundedSymbolMul (boundedSymbolMul du k) u)
        (boundedSymbolMul (boundedSymbolMul u dk) u))
      (boundedSymbolMul (boundedSymbolMul u k) du))
  have hm : m.operator μ =
      threeWeightReferenceVariation (u.operator μ) (v.operator μ) (k.operator μ)
        (du.operator μ) (dv.operator μ) (dk.operator μ) := by
    simp only [m, boundedSymbolAdd_operator, boundedSymbolSub_operator,
      boundedSymbolMul_operator, threeWeightReferenceVariation]
  rw [← hm, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [cyclicFreeVariationSymbol, m, boundedSymbolAdd, boundedSymbolSub, boundedSymbolMul]
  ring

end HighDimensionalNeumannPolya
