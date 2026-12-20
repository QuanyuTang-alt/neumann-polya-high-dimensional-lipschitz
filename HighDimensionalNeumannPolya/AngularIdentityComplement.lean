module

public import HighDimensionalNeumannPolya.OriginalAngularResolvent

/-! The actual angular sandwich resolvent is the identity on its complement. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def angularComplementSymbol (s : Set α) (hs : MeasurableSet s) : BoundedSymbol α where
  symbol x := if x ∈ s then 0 else 1
  measurable := measurable_const.ite hs measurable_const
  bound := 1
  norm_le x := by by_cases hx : x ∈ s <;> simp only [hx, ↓reduceIte] <;> norm_num

theorem boundedSymbol_operator_eq_zero (μ : Measure α) (m : BoundedSymbol α)
    (hm : ∀ x, m.symbol x = 0) : m.operator μ = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  exact m.norm_operator_le_of_norm_bound μ (by norm_num) (by intro x; rw [hm x]; simp)

theorem angularComplement_mul_zero (μ : Measure α) (s : Set α) (hs : MeasurableSet s)
    (b : BoundedSymbol α) (hb : ∀ x ∉ s, b.symbol x = 0) :
    b.operator μ * (angularComplementSymbol s hs).operator μ = 0 := by
  rw [← boundedSymbolMul_operator]
  apply boundedSymbol_operator_eq_zero
  intro x
  by_cases hx : x ∈ s
  · simp only [boundedSymbolMul, angularComplementSymbol, hx, ↓reduceIte, mul_zero]
  · simp only [boundedSymbolMul, angularComplementSymbol, hx, ↓reduceIte, hb x hx,
      zero_mul]

theorem angularSandwich_identity_complement (μ : Measure α) (s : Set α)
    (hs : MeasurableSet s) (b J : BoundedSymbol α)
    (hb : ∀ x ∉ s, b.symbol x = 0)
    (Z : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : IsUnit (1 - J.operator μ * b.operator μ * Z * b.operator μ * J.operator μ)) :
    let T := J.operator μ * b.operator μ * Z * b.operator μ * J.operator μ
    let C := (angularComplementSymbol s hs).operator μ
    relativeResolvent T * C = C ∧ C * relativeResolvent T = C := by
  let C := (angularComplementSymbol s hs).operator μ
  have hbC : b.operator μ * C = 0 := angularComplement_mul_zero μ s hs b hb
  have hCb : C * b.operator μ = 0 := by
    rw [boundedSymbol_operator_mul_comm μ]
    exact hbC
  have hJb := boundedSymbol_operator_mul_comm μ b J
  have hCJ := boundedSymbol_operator_mul_comm μ (angularComplementSymbol s hs) J
  have hright : (J.operator μ * b.operator μ * Z * b.operator μ * J.operator μ) * C = 0 := by
    calc
      _ = J.operator μ * b.operator μ * Z * (b.operator μ * J.operator μ) * C := by
        noncomm_ring
      _ = J.operator μ * b.operator μ * Z * J.operator μ * (b.operator μ * C) := by
        rw [hJb]; noncomm_ring
      _ = 0 := by rw [hbC, mul_zero]
  have hleft : C * (J.operator μ * b.operator μ * Z * b.operator μ * J.operator μ) = 0 := by
    calc
      _ = (C * J.operator μ) * b.operator μ * Z * b.operator μ * J.operator μ := by
        noncomm_ring
      _ = J.operator μ * (C * b.operator μ) * Z * b.operator μ * J.operator μ := by
        rw [hCJ]; noncomm_ring
      _ = 0 := by rw [hCb, mul_zero, zero_mul, zero_mul, zero_mul]
  exact ⟨relativeResolvent_identity_right _ C hT hright,
    relativeResolvent_identity_left _ C hT hleft⟩

end HighDimensionalNeumannPolya
