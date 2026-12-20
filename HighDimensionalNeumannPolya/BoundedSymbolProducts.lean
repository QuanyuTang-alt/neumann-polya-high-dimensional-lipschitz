module

public import HighDimensionalNeumannPolya.FreeLocalizedTrace

/-! Literal finite products of bounded symbols and their L² operators. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def boundedSymbolOne : BoundedSymbol α where
  symbol _ := 1
  measurable := measurable_const
  bound := 1
  norm_le _ := by norm_num

def boundedSymbolMul (u v : BoundedSymbol α) : BoundedSymbol α where
  symbol x := u.symbol x * v.symbol x
  measurable := u.measurable.mul v.measurable
  bound := u.bound * v.bound
  norm_le x := by
    rw [norm_mul, NNReal.coe_mul]
    exact mul_le_mul (u.norm_le x) (v.norm_le x) (norm_nonneg _) u.bound.coe_nonneg

def boundedSymbolProduct : List (BoundedSymbol α) → BoundedSymbol α
  | [] => boundedSymbolOne
  | u :: us => boundedSymbolMul u (boundedSymbolProduct us)

theorem boundedSymbolOne_operator (μ : Measure α) :
    (boundedSymbolOne (α := α)).operator μ = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [boundedSymbolOne.operator_coeFn μ f] with x hx
  change boundedSymbolOne.operator μ f x = f x
  simpa only [boundedSymbolOne, one_mul] using hx

theorem boundedSymbolMul_operator (μ : Measure α) (u v : BoundedSymbol α) :
    (boundedSymbolMul u v).operator μ = u.operator μ * v.operator μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(boundedSymbolMul u v).operator_coeFn μ f,
    u.operator_coeFn μ (v.operator μ f), v.operator_coeFn μ f] with x huv hu hv
  change (boundedSymbolMul u v).operator μ f x = u.operator μ (v.operator μ f) x
  rw [huv, hu, hv]
  exact mul_assoc _ _ _

theorem boundedSymbol_operator_mul_comm (μ : Measure α) (u v : BoundedSymbol α) :
    u.operator μ * v.operator μ = v.operator μ * u.operator μ := by
  rw [← boundedSymbolMul_operator, ← boundedSymbolMul_operator]
  exact BoundedSymbol.operator_eq_of_symbol_eq _ μ _ (fun x => mul_comm _ _)

theorem boundedSymbolProduct_operator (μ : Measure α) (us : List (BoundedSymbol α)) :
    (boundedSymbolProduct us).operator μ = (us.map (fun u => u.operator μ)).prod := by
  induction us with
  | nil => exact boundedSymbolOne_operator μ
  | cons u us ih =>
    simp only [boundedSymbolProduct, boundedSymbolMul_operator, List.map_cons, List.prod_cons,
      ih]

theorem boundedSymbolProduct_symbol (us : List (BoundedSymbol α)) (x : α) :
    (boundedSymbolProduct us).symbol x = (us.map (fun u => u.symbol x)).prod := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [boundedSymbolProduct, boundedSymbolMul, List.map_cons, List.prod_cons, ih]

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem boundedSymbolProduct_supported (R : ℝ≥0) (us : List (BoundedSymbol (Point d)))
    (hne : us ≠ []) (hs : ∀ u ∈ us, ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → u.symbol ξ = 0) :
    ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → (boundedSymbolProduct us).symbol ξ = 0 := by
  cases us with
  | nil => exact (hne rfl).elim
  | cons u us =>
    intro ξ hξ
    change u.symbol ξ * (boundedSymbolProduct us).symbol ξ = 0
    rw [hs u (by simp) ξ hξ, zero_mul]

theorem boundedSymbolProduct_position_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (us : List (BoundedSymbol (Point d))) (hne : us ≠ [])
    (hs : ∀ u ∈ us, ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → u.symbol ξ = 0) :
    IsTraceClass (positionProjection Ω * (boundedSymbolProduct us).operator volume *
      positionProjection Ω) ∧
        operatorTrace (positionProjection Ω * (boundedSymbolProduct us).operator volume *
          positionProjection Ω) =
            (domainVolume (Ω : Set (Point d)) : ℂ) *
              ∫ ξ, (us.map (fun u => u.symbol ξ)).prod := by
  have hsupport := boundedSymbolProduct_supported R us hne hs
  have h := supported_positionMultiplier_trace Ω hfinite R (boundedSymbolProduct us) hsupport
    (boundedSymbol_norm_sq_integrable_of_support _ R (by
      intro ξ hξ
      apply hsupport ξ
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ))
  simpa only [boundedSymbolProduct_symbol] using h

end HighDimensionalNeumannPolya
