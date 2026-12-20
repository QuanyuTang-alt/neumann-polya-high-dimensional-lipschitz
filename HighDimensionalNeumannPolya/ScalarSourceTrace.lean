module

public import HighDimensionalNeumannPolya.BudgetedCoefficientUniformTrace
public import HighDimensionalNeumannPolya.FrameScalarTraceMeasurability

/-!
Literal finite source traces, written independently of any scalar budgets.
Joint coefficient measurability gives Haar measurability of the actual
multi-coefficient trace and its genuine free integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {β : Type*} {d : ℕ}

def scalarSourceWordOperator (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List β) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (xs.map (fun x => (f x).operator volume * (k x).operator Ω τ hτ)).prod

def scalarSourceFreeValue (xs : List β) (f : β → BoundedSymbol (Point d)) (ξ : Point d) : ℂ :=
  (xs.map (fun x => (f x).symbol ξ)).prod

def scalarSourceRelativeTrace (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List β) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) : ℂ :=
  operatorTrace (scalarSourceWordOperator Ω τ hτ xs f k) -
    ((domainVolume (Ω : Set (Point d)) : ℂ) * (xs.map (fun x => (k x).freeScalar)).prod) *
      ∫ ξ, scalarSourceFreeValue xs f ξ

theorem budgetedSourceRelativeTrace_eq_scalar (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List β) (f : β → BudgetedSourceLetter d) :
    budgetedSourceRelativeTrace Ω τ hτ (xs.map f) =
      scalarSourceRelativeTrace Ω τ hτ xs (fun x => (f x).weight.symbol) (fun x => (f x).kind) := by
  simp only [budgetedSourceRelativeTrace, scalarSourceRelativeTrace, budgetedSourceWordOperator,
    scalarSourceWordOperator, budgetedSourceFreeCoefficient, budgetedSourceFreeSymbol,
    boundedSymbolProduct_symbol, List.map_map, Function.comp_def, BudgetedSymbol.boundedSymbol,
    BudgetedSourceLetter.operator, scalarSourceFreeValue]

def unbudgetedSourceLetter (m : BoundedSymbol (Point d)) (k : RadialKernelKind) :
    BudgetedSourceLetter d := ⟨⟨m, m.bound, m.norm_le, 0⟩, k⟩

theorem scalarSourceWordOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (xs : List β) (hn : 2 ≤ xs.length)
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hC : ∀ x ∈ xs, ∀ ξ, (C.symbol v).symbol ξ * (f x).symbol ξ = (f x).symbol ξ) :
    IsTraceClass (scalarSourceWordOperator Ω τ hτ xs f k) := by
  let as := xs.map (fun x => unbudgetedSourceLetter (f x) (k x))
  have hna : 2 ≤ as.length := by rw [List.length_map]; exact hn
  have hCa : ∀ a ∈ as, ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hC x hx
  have h := budgetedSourceWordOperator_isTraceClass_of_length Ω hfinite v τ hτ C as hna hCa
  simpa only [as, budgetedSourceWordOperator, List.map_map, Function.comp_def,
    unbudgetedSourceLetter, BudgetedSourceLetter.operator, scalarSourceWordOperator] using h

theorem scalarSourceFreeValue_joint_measurable (xs : List β)
    (f : OrthogonalFrame d → β → BoundedSymbol (Point d))
    (hf : ∀ x ∈ xs, Measurable (fun z : OrthogonalFrame d × Point d => (f z.1 x).symbol z.2)) :
    Measurable (fun z : OrthogonalFrame d × Point d => scalarSourceFreeValue xs (f z.1) z.2) := by
  induction xs with
  | nil => exact measurable_const
  | cons x xs ih =>
    exact (hf x List.mem_cons_self).mul (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)))

theorem scalarSourceRelativeTrace_aestronglyMeasurable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile) (xs : List β) (hn : 2 ≤ xs.length)
    (f : OrthogonalFrame d → β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hf : ∀ x ∈ xs, WeaklyMeasurableOperators (fun U => (f U x).operator volume))
    (hj : ∀ x ∈ xs, Measurable (fun z : OrthogonalFrame d × Point d => (f z.1 x).symbol z.2))
    (hC : ∀ U x, x ∈ xs → ∀ ξ, (C.symbol v).symbol ξ * (f U x).symbol ξ = (f U x).symbol ξ) :
    AEStronglyMeasurable (fun U => scalarSourceRelativeTrace Ω τ hτ xs (f U) k) (frameAverage d) := by
  have hw : WeaklyMeasurableOperators (fun U => scalarSourceWordOperator Ω τ hτ xs (f U) k) := by
    apply WeaklyMeasurableOperators.list_prod
    intro x hx
    exact (hf x hx).mul (WeaklyMeasurableOperators.const ((k x).operator Ω τ hτ))
  have ht := hw.trace (frameAverage d) (Filter.Eventually.of_forall fun U =>
    scalarSourceWordOperator_isTraceClass Ω hfinite v τ hτ C xs hn (f U) k
      (fun x hx => hC U x hx))
  have hm := scalarSourceFreeValue_joint_measurable xs f hj
  have hi : Measurable (fun U : OrthogonalFrame d => ∫ ξ, scalarSourceFreeValue xs (f U) ξ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact ht.sub (hi.aestronglyMeasurable.const_mul _)

end HighDimensionalNeumannPolya
