module

public import HighDimensionalNeumannPolya.ComplexRootMultiplier
public import HighDimensionalNeumannPolya.MultiplierNumericalCoercivity
public import HighDimensionalNeumannPolya.WeightedSandwichResolvent

/-!
The weighted resolvent bound on genuine L² spaces, using principal
denominator-root and real positive weight multipliers. The outside
factors are bounded by a pointwise weighted denominator estimate,
so the bound does not use the supremum of the denominator itself.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

theorem realWeight_symbol_eq (F : BoundedSymbol α)
    (hF : ∀ x, (F.symbol x).im = 0) (x : α) :
    F.symbol x = ((F.symbol x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [hF x]

theorem weightedRootMultiplier_outside_bound (μ : Measure α) (m F : BoundedSymbol α)
    (hFreal : ∀ x, (F.symbol x).im = 0) (hF : ∀ x, 1 ≤ (F.symbol x).re)
    {C : ℝ} (hC : 0 ≤ C)
    (hmF : ∀ x, ‖m.symbol x‖ ≤ C ^ 2 * ((F.symbol x).re) ^ 2) :
    ‖Ring.inverse (F.operator μ) * (boundedSymbolComplexRoot m).operator μ‖ ≤ C ∧
      ‖(boundedSymbolComplexRoot m).operator μ * Ring.inverse (F.operator μ)‖ ≤ C := by
  have hFnorm (x : α) : (1 : ℝ) ≤ ‖F.symbol x‖ :=
    (hF x).trans (Complex.re_le_norm _)
  let G := boundedSymbolComplexInverse F (by norm_num : (0 : ℝ) < 1) hFnorm
  have hG : Ring.inverse (F.operator μ) = G.operator μ :=
    boundedSymbolComplexInverse_operator_eq μ F (by norm_num) hFnorm
  have hpoint (x : α) :
      ‖(boundedSymbolMul G (boundedSymbolComplexRoot m)).symbol x‖ ≤ C := by
    change ‖(F.symbol x)⁻¹ * Complex.sqrt (m.symbol x)‖ ≤ C
    rw [realWeight_symbol_eq F hFreal x, mul_comm, ← div_eq_mul_inv]
    exact principalRoot_weighted_norm_le hC
      (lt_of_lt_of_le (by norm_num) (hF x)) (hmF x)
  have hleft : ‖G.operator μ * (boundedSymbolComplexRoot m).operator μ‖ ≤ C := by
    rw [← boundedSymbolMul_operator]
    exact BoundedSymbol.norm_operator_le_of_norm_bound _ μ hC hpoint
  rw [hG]
  refine ⟨hleft, ?_⟩
  rw [boundedSymbol_operator_mul_comm μ]
  exact hleft

theorem weightedRootMultiplier_relativeResolvent_bound (μ : Measure α)
    (m F : BoundedSymbol α)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ^ 2 ≤ (m.symbol x).re)
    (hFreal : ∀ x, (F.symbol x).im = 0) (hF : ∀ x, 1 ≤ (F.symbol x).re)
    {C : ℝ} (hC : 0 ≤ C)
    (hmF : ∀ x, ‖m.symbol x‖ ≤ C ^ 2 * ((F.symbol x).re) ^ 2)
    (Z : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hZ : IsSelfAdjoint Z)
    {c : ℝ≥0} (hc : 0 < c) (him : ∀ᵐ x ∂μ, (c : ℝ) ≤ (m.symbol x).im) :
    let D := (boundedSymbolComplexRoot m).operator μ
    IsUnit (1 - Ring.inverse D * Z * Ring.inverse D) ∧
      ‖Ring.inverse (F.operator μ) *
          relativeResolvent (Ring.inverse D * Z * Ring.inverse D) *
            Ring.inverse (F.operator μ)‖ ≤ C ^ 2 / c := by
  let D := (boundedSymbolComplexRoot m).operator μ
  have hD := boundedSymbolComplexRoot_isUnit μ m hδ hm
  have hbound := weightedRootMultiplier_outside_bound μ m F hFreal hF hC hmF
  have hnum (v : Lp ℂ 2 μ) :
      (c : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, (D * D) v⟫_ℂ).im := by
    change _ ≤ (⟪v, ((boundedSymbolComplexRoot m).operator μ *
      (boundedSymbolComplexRoot m).operator μ) v⟫_ℂ).im
    rw [boundedSymbolComplexRoot_operator_square]
    exact m.inner_operator_im_lower μ him v
  exact weightedDenominatorSandwich_inverse_uniform D Z (F.operator μ)
    hD hZ hc hnum hC hbound.1 hbound.2

end HighDimensionalNeumannPolya
