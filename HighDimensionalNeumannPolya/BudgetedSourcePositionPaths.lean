module

public import HighDimensionalNeumannPolya.BudgetedSourceProjectionTrace

/-!
The literal compact source path for position kernels and arbitrary scalar
coefficients. Every right cutoff is the same original radial profile.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def CompactRadialProfile.budgetedSymbol (C : CompactRadialProfile) (v T : ℝ) :
    BudgetedSymbol d :=
  ⟨C.symbol v, C.bound, (C.symbol v).norm_le, C.commutatorBound T⟩

def BudgetedSourceLetter.positionPath (C : CompactRadialProfile) (v T : ℝ)
    (a : BudgetedSourceLetter d) : List (SymbolProjectionPathFactor d) :=
  [.multiplier a.weight, .projection, .multiplier (C.budgetedSymbol v T)]

def budgetedSourcePositionPath (C : CompactRadialProfile) (v T : ℝ)
    (as : List (BudgetedSourceLetter d)) : List (SymbolProjectionPathFactor d) :=
  as.flatMap (BudgetedSourceLetter.positionPath C v T)

theorem budgetedSourcePositionPath_append (C : CompactRadialProfile) (v T : ℝ)
    (as bs : List (BudgetedSourceLetter d)) :
    budgetedSourcePositionPath C v T (as ++ bs) =
      budgetedSourcePositionPath C v T as ++ budgetedSourcePositionPath C v T bs := by
  simp only [budgetedSourcePositionPath, List.flatMap_append]

theorem budgetedSourcePositionPath_operator (Ω : Opens (Point d)) (v T : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hk : ∀ a ∈ as, a.kind = .position) :
    projectionPathWord (positionProjection Ω)
      (symbolProjectionPath (budgetedSourcePositionPath C v T as)) =
      budgetedSourceCompactWordOperator Ω v τ hτ C as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ht := ih (fun b hb => hk b (List.mem_cons_of_mem a hb))
    change projectionPathWord (positionProjection Ω)
      (symbolProjectionPath (a.positionPath C v T ++ budgetedSourcePositionPath C v T as)) = _
    rw [symbolProjectionPath_append, projectionPathWord_append, ht]
    simp only [BudgetedSourceLetter.positionPath, symbolProjectionPath, projectionPathWord,
      BudgetedSymbol.letter, CompactRadialProfile.budgetedSymbol, mul_one,
      budgetedSourceCompactWordOperator, List.map_cons, List.prod_cons,
      BudgetedSourceLetter.operator, hk a List.mem_cons_self, RadialKernelKind.operator, mul_assoc]

theorem budgetedSourcePositionPath_hasProjection (C : CompactRadialProfile) (v T : ℝ)
    (as : List (BudgetedSourceLetter d)) (hne : as ≠ []) :
    projectionPathHasProjection (symbolProjectionPath (budgetedSourcePositionPath C v T as)) =
      true := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as => rfl

theorem budgetedSourcePositionPath_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (C : CompactRadialProfile) {v t T : ℝ} (hCt : v + C.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (as : List (BudgetedSourceLetter d))
    (hc : ∀ a ∈ as,
      ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite) a.weight.letter) :
    ∀ a ∈ budgetedSourcePositionPath C v T as,
      SymbolProjectionPathControlled Ω (relativeHeatMass Ω hfinite) a := by
  have hC := C.letter_controlled Ω hfinite hpos hd hCt ht htT hp
  intro a ha
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
  simp only [BudgetedSourceLetter.positionPath, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact (hc q hq).2
  · trivial
  · exact hC.2

end HighDimensionalNeumannPolya
