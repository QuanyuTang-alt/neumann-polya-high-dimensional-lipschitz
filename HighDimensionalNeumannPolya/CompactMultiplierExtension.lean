module

public import HighDimensionalNeumannPolya.CompactOriginalAnalyticFamily
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
Zero extension of a continuous multiplier on a fixed compact frequency
set is a bounded linear map into operators on the full L² space.
Multiplication by the fixed angular weight preserves norm holomorphy.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal Classical BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]

def compactExtensionSymbol (s : Set α) (hs : MeasurableSet s) (f : s →ᵇ ℂ) :
    BoundedSymbol α where
  symbol x := if hx : x ∈ s then f ⟨x, hx⟩ else 0
  measurable := f.continuous.measurable.dite measurable_const hs
  bound := ‖f‖₊
  norm_le x := by
    by_cases hx : x ∈ s
    · simpa only [hx, ↓reduceDIte, coe_nnNorm] using f.norm_coe_le_norm ⟨x, hx⟩
    · simp only [hx, ↓reduceDIte, norm_zero]
      exact norm_nonneg f

def compactExtensionMultiplier (μ : Measure α) (s : Set α) (hs : MeasurableSet s) :
    (s →ᵇ ℂ) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  refine LinearMap.mkContinuous
    { toFun f := (compactExtensionSymbol s hs f).operator μ
      map_add' f g := ?_
      map_smul' z f := ?_ } 1 ?_
  · rw [← boundedSymbolAdd_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro x
    by_cases hx : x ∈ s
    · simp only [compactExtensionSymbol, boundedSymbolAdd, hx, ↓reduceDIte]
      rfl
    · simp only [compactExtensionSymbol, boundedSymbolAdd, hx, ↓reduceDIte, add_zero]
  · apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [(compactExtensionSymbol s hs (z • f)).operator_coeFn μ u,
      (compactExtensionSymbol s hs f).operator_coeFn μ u,
      Lp.coeFn_smul z ((compactExtensionSymbol s hs f).operator μ u)] with x hz hf hs'
    change (compactExtensionSymbol s hs (z • f)).operator μ u x =
      (z • (compactExtensionSymbol s hs f).operator μ u) x
    rw [hz, hs']
    simp only [Pi.smul_apply, smul_eq_mul, hf]
    by_cases hx : x ∈ s
    · simp only [compactExtensionSymbol, hx, ↓reduceDIte]
      change (z * f ⟨x, hx⟩) * u x = z * (f ⟨x, hx⟩ * u x)
      exact mul_assoc _ _ _
    · simp only [compactExtensionSymbol, hx, ↓reduceDIte, zero_mul, mul_zero]
  · intro f
    change ‖(compactExtensionSymbol s hs f).operator μ‖ ≤ 1 * ‖f‖
    simpa only [one_mul, compactExtensionSymbol, coe_nnNorm] using
      (compactExtensionSymbol s hs f).norm_operator_le μ

def localizedCompactMultiplier (μ : Measure α) (s : Set α) (hs : MeasurableSet s)
    (b : BoundedSymbol α) :
    (s →ᵇ ℂ) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (ContinuousLinearMap.mul ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (b.operator μ)).comp
    (compactExtensionMultiplier μ s hs)

theorem localizedCompactMultiplier_eq (μ : Measure α) (s : Set α)
    (hs : MeasurableSet s) (b J : BoundedSymbol α) (f : s →ᵇ ℂ)
    (hb : ∀ x ∉ s, b.symbol x = 0) (hJ : ∀ x : s, f x = J.symbol x) :
    localizedCompactMultiplier μ s hs b f = b.operator μ * J.operator μ := by
  change b.operator μ * (compactExtensionSymbol s hs f).operator μ = _
  rw [← boundedSymbolMul_operator, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro x
  by_cases hx : x ∈ s
  · simp only [boundedSymbolMul, compactExtensionSymbol, hx, ↓reduceDIte, hJ ⟨x, hx⟩]
  · simp only [boundedSymbolMul, compactExtensionSymbol, hx, ↓reduceDIte, hb x hx,
      zero_mul]

theorem differentiableAt_localizedCompactMultiplier (μ : Measure α) (s : Set α)
    (hs : MeasurableSet s) (b : BoundedSymbol α) (f : ℂ → s →ᵇ ℂ) {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun w => localizedCompactMultiplier μ s hs b (f w)) z :=
  (localizedCompactMultiplier μ s hs b).differentiableAt.comp z hf

end HighDimensionalNeumannPolya
