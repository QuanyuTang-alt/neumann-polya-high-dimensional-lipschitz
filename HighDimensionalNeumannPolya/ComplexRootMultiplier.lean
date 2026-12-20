module

public import HighDimensionalNeumannPolya.AnalyticDenominatorRoot
public import HighDimensionalNeumannPolya.BoundedSymbolProducts

/-!
Measurable principal-root and inverse multipliers on genuine L² spaces.
Their squares and two-sided inverses are identified as operators.
The positive-real-part and weighted estimates remain pointwise.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

theorem measurable_principalRoot {f : α → ℂ} (hf : Measurable f) :
    Measurable (fun x => Complex.sqrt (f x)) := by
  have hre := Complex.measurable_re.comp hf
  have him := Complex.measurable_im.comp hf
  have hp : Measurable (fun x => (Real.sqrt ((‖f x‖ + (f x).re) / 2) : ℂ)) :=
    Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp ((hf.norm.add hre).div_const 2))
  have hn : Measurable (fun x => (Real.sqrt ((‖f x‖ - (f x).re) / 2) : ℂ)) :=
    Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp ((hf.norm.sub hre).div_const 2))
  have hs : Measurable (fun x => if 0 ≤ (f x).im then (1 : ℂ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const him) measurable_const measurable_const
  convert hp.add (((hs.mul hn).mul_const Complex.I)) using 1
  funext x
  exact Complex.sqrt_eq_real_add_ite

def boundedSymbolComplexRoot (m : BoundedSymbol α) : BoundedSymbol α where
  symbol x := Complex.sqrt (m.symbol x)
  measurable := measurable_principalRoot m.measurable
  bound := ⟨Real.sqrt m.bound, Real.sqrt_nonneg _⟩
  norm_le x := by
    have hs := principalRoot_norm_sq (m.symbol x)
    have hr := Real.sq_sqrt m.bound.coe_nonneg
    change ‖Complex.sqrt (m.symbol x)‖ ≤ Real.sqrt m.bound
    nlinarith only [hs, hr, m.norm_le x, norm_nonneg (Complex.sqrt (m.symbol x)),
      Real.sqrt_nonneg (m.bound : ℝ)]

def inversePrincipalRootBoundedSymbol (f : α → ℂ) (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) (hreal : ∀ x, δ ^ 2 ≤ (f x).re) : BoundedSymbol α where
  symbol x := (Complex.sqrt (f x))⁻¹
  measurable := (measurable_principalRoot hf).inv
  bound := ⟨δ⁻¹, (inv_pos.mpr hδ).le⟩
  norm_le x := inversePrincipalRoot_norm_le hδ (hreal x)

def boundedSymbolComplexInverse (m : BoundedSymbol α) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ x, δ ≤ ‖m.symbol x‖) : BoundedSymbol α where
  symbol x := (m.symbol x)⁻¹
  measurable := m.measurable.inv
  bound := ⟨δ⁻¹, (inv_pos.mpr hδ).le⟩
  norm_le x := by rw [norm_inv]; exact inv_anti₀ hδ (hm x)

theorem BoundedSymbol.norm_operator_le_of_norm_bound (m : BoundedSymbol α)
    (μ : Measure α) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ x, ‖m.symbol x‖ ≤ C) :
    ‖m.operator μ‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m.operator_coeFn μ f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)

theorem boundedSymbolComplexRoot_operator_square (μ : Measure α) (m : BoundedSymbol α) :
    (boundedSymbolComplexRoot m).operator μ * (boundedSymbolComplexRoot m).operator μ =
      m.operator μ := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro x
  change Complex.sqrt (m.symbol x) * Complex.sqrt (m.symbol x) = _
  simpa only [pow_two] using principalRoot_square (m.symbol x)

theorem boundedSymbolComplexInverse_operator_mul (μ : Measure α)
    (m : BoundedSymbol α) {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ≤ ‖m.symbol x‖) :
    m.operator μ * (boundedSymbolComplexInverse m hδ hm).operator μ = 1 := by
  rw [← boundedSymbolOne_operator μ, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro x
  have hne : m.symbol x ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hm x))
  exact mul_inv_cancel₀ hne

theorem boundedSymbolComplexInverse_mul_operator (μ : Measure α)
    (m : BoundedSymbol α) {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ≤ ‖m.symbol x‖) :
    (boundedSymbolComplexInverse m hδ hm).operator μ * m.operator μ = 1 := by
  rw [boundedSymbol_operator_mul_comm μ, boundedSymbolComplexInverse_operator_mul]

theorem boundedSymbolComplexInverse_operator_isUnit (μ : Measure α)
    (m : BoundedSymbol α) {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ≤ ‖m.symbol x‖) :
    IsUnit (m.operator μ) :=
  isUnit_iff_exists.mpr ⟨(boundedSymbolComplexInverse m hδ hm).operator μ,
    boundedSymbolComplexInverse_operator_mul μ m hδ hm,
    boundedSymbolComplexInverse_mul_operator μ m hδ hm⟩

theorem boundedSymbolComplexInverse_operator_eq (μ : Measure α)
    (m : BoundedSymbol α) {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ≤ ‖m.symbol x‖) :
    Ring.inverse (m.operator μ) = (boundedSymbolComplexInverse m hδ hm).operator μ := by
  have hu := boundedSymbolComplexInverse_operator_isUnit μ m hδ hm
  apply hu.mul_left_inj.mp
  rw [Ring.inverse_mul_cancel _ hu, boundedSymbolComplexInverse_mul_operator]

theorem boundedSymbolComplexRoot_isUnit (μ : Measure α)
    (m : BoundedSymbol α) {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ^ 2 ≤ (m.symbol x).re) :
    IsUnit ((boundedSymbolComplexRoot m).operator μ) := by
  apply boundedSymbolComplexInverse_operator_isUnit μ _ hδ
  intro x
  have hs := principalRoot_norm_sq (m.symbol x)
  change δ ≤ ‖Complex.sqrt (m.symbol x)‖
  nlinarith only [hs, hm x, Complex.re_le_norm (m.symbol x),
    norm_nonneg (Complex.sqrt (m.symbol x))]

end HighDimensionalNeumannPolya
