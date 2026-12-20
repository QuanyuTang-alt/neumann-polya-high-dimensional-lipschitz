module

public import HighDimensionalNeumannPolya.BoundedSymbolLinear
public import HighDimensionalNeumannPolya.BoundedSymbolSquareRoot

/-! Literal positive and negative parts of a real bounded symbol. -/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def boundedSymbolPositivePart (m : BoundedSymbol α) : BoundedSymbol α where
  symbol x := ((max (m.symbol x).re 0 : ℝ) : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((Complex.measurable_re.comp m.measurable).max measurable_const)
  bound := m.bound
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((Complex.re_le_norm _).trans (m.norm_le x)) m.bound.coe_nonneg

def boundedSymbolNegativePart (m : BoundedSymbol α) : BoundedSymbol α where
  symbol x := ((max (-(m.symbol x).re) 0 : ℝ) : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((Complex.measurable_re.comp m.measurable).neg.max measurable_const)
  bound := m.bound
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le _ m.bound.coe_nonneg
    have h := (abs_le.mp (Complex.abs_re_le_norm (m.symbol x))).1
    linarith only [h, m.norm_le x]

theorem boundedSymbolPositivePart_real (m : BoundedSymbol α) (x : α) :
    ((boundedSymbolPositivePart m).symbol x).im = 0 := Complex.ofReal_im _

theorem boundedSymbolNegativePart_real (m : BoundedSymbol α) (x : α) :
    ((boundedSymbolNegativePart m).symbol x).im = 0 := Complex.ofReal_im _

theorem boundedSymbolPositivePart_nonneg (m : BoundedSymbol α) (x : α) :
    0 ≤ ((boundedSymbolPositivePart m).symbol x).re := le_max_right _ _

theorem boundedSymbolNegativePart_nonneg (m : BoundedSymbol α) (x : α) :
    0 ≤ ((boundedSymbolNegativePart m).symbol x).re := le_max_right _ _

theorem boundedSymbol_signed_decomposition (m : BoundedSymbol α)
    (hm : ∀ x, (m.symbol x).im = 0) (x : α) :
    m.symbol x = (boundedSymbolPositivePart m).symbol x - (boundedSymbolNegativePart m).symbol x := by
  apply Complex.ext
  · change (m.symbol x).re = max (m.symbol x).re 0 - max (-(m.symbol x).re) 0
    by_cases h : 0 ≤ (m.symbol x).re
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have hn : (m.symbol x).re ≤ 0 := (lt_of_not_ge h).le
      rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
  · simp only [boundedSymbolPositivePart, boundedSymbolNegativePart, Complex.sub_im,
      Complex.ofReal_im, sub_self, hm]

theorem boundedSymbol_signed_decomposition_operator (μ : Measure α) (m : BoundedSymbol α)
    (hm : ∀ x, (m.symbol x).im = 0) :
    m.operator μ = (boundedSymbolPositivePart m).operator μ - (boundedSymbolNegativePart m).operator μ := by
  rw [← boundedSymbolSub_operator]
  exact BoundedSymbol.operator_eq_of_symbol_eq _ μ _ (boundedSymbol_signed_decomposition m hm)

theorem boundedSymbolPositivePart_zero (m : BoundedSymbol α) {x : α} (hx : m.symbol x = 0) :
    (boundedSymbolPositivePart m).symbol x = 0 := by
  simp only [boundedSymbolPositivePart, hx, Complex.zero_re, max_self, Complex.ofReal_zero]

theorem boundedSymbolNegativePart_zero (m : BoundedSymbol α) {x : α} (hx : m.symbol x = 0) :
    (boundedSymbolNegativePart m).symbol x = 0 := by
  simp only [boundedSymbolNegativePart, hx, Complex.zero_re, neg_zero, max_self, Complex.ofReal_zero]

end HighDimensionalNeumannPolya
