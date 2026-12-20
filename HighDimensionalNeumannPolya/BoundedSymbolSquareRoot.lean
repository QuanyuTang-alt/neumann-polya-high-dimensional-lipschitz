module

public import HighDimensionalNeumannPolya.BoundedSymbolProducts

/-! Literal nonnegative square roots of bounded measurable symbols. -/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def boundedSymbolSquareRoot (m : BoundedSymbol α) : BoundedSymbol α where
  symbol x := (Real.sqrt (m.symbol x).re : ℂ)
  measurable := Complex.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (Complex.measurable_re.comp m.measurable))
  bound := ⟨Real.sqrt m.bound, Real.sqrt_nonneg _⟩
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans (m.norm_le x))

theorem boundedSymbolSquareRoot_selfAdjoint (μ : Measure α) (m : BoundedSymbol α) :
    IsSelfAdjoint ((boundedSymbolSquareRoot m).operator μ) :=
  (boundedSymbolSquareRoot m).operator_selfAdjoint μ (fun x => by
    simp only [boundedSymbolSquareRoot, Complex.conj_ofReal])

theorem boundedSymbolSquareRoot_square (m : BoundedSymbol α)
    (hr : ∀ x, (m.symbol x).im = 0) (hn : ∀ x, 0 ≤ (m.symbol x).re) (x : α) :
    (boundedSymbolSquareRoot m).symbol x * (boundedSymbolSquareRoot m).symbol x =
      m.symbol x := by
  change (Real.sqrt (m.symbol x).re : ℂ) * (Real.sqrt (m.symbol x).re : ℂ) = _
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hn x)]
  exact Complex.ext (by simp) (by simp [hr x])

theorem boundedSymbolSquareRoot_operator_square (μ : Measure α) (m : BoundedSymbol α)
    (hr : ∀ x, (m.symbol x).im = 0) (hn : ∀ x, 0 ≤ (m.symbol x).re) :
    (boundedSymbolSquareRoot m).operator μ * (boundedSymbolSquareRoot m).operator μ =
      m.operator μ := by
  rw [← boundedSymbolMul_operator]
  exact BoundedSymbol.operator_eq_of_symbol_eq _ μ _ (boundedSymbolSquareRoot_square m hr hn)

theorem boundedSymbolSquareRoot_zero (m : BoundedSymbol α) {x : α} (hx : m.symbol x = 0) :
    (boundedSymbolSquareRoot m).symbol x = 0 := by
  simp only [boundedSymbolSquareRoot, hx, Complex.zero_re, Real.sqrt_zero, Complex.ofReal_zero]

end HighDimensionalNeumannPolya
