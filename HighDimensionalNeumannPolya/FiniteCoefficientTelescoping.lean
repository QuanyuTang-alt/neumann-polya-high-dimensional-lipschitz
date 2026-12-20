module

public import HighDimensionalNeumannPolya.SeparatedFrameSourceExpansion

/-!
Exact finite coefficient telescoping, in the original word order.
Each summand has the original prefix, one literal coefficient
difference, and the approximating suffix. The identities apply to
the actual source operators and to their scalar free products.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

section Algebra

variable {β A : Type*} [Ring A]

def coefficientReplacementTerms (u v : β → A) : List β → List A
  | [] => []
  | a :: as => (u a - v a) * (as.map v).prod ::
      (coefficientReplacementTerms u v as).map (fun x => u a * x)

theorem list_mul_sum (z : A) (as : List A) :
    (as.map (fun x => z * x)).sum = z * as.sum := by
  induction as with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem coefficientReplacementTerms_sum (u v : β → A) (as : List β) :
    (coefficientReplacementTerms u v as).sum =
      (as.map u).prod - (as.map v).prod := by
  induction as with
  | nil => simp only [coefficientReplacementTerms, List.sum_nil, List.map_nil,
      List.prod_nil, sub_self]
  | cons a as ih =>
    simp only [coefficientReplacementTerms, List.sum_cons, list_mul_sum, ih,
      List.map_cons, List.prod_cons, mul_sub, sub_mul]
    abel

end Algebra

variable {d : ℕ}

structure SourceCoefficientReplacement (d : ℕ) where
  original : BoundedSymbol (NeumannProduct.Point d)
  approximation : BoundedSymbol (NeumannProduct.Point d)
  kind : RadialKernelKind

open NeumannProduct (Point)
open ComplexNeumann

def SourceCoefficientReplacement.originalOperator (a : SourceCoefficientReplacement d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  a.original.operator volume * a.kind.operator Ω τ hτ

def SourceCoefficientReplacement.approximationOperator (a : SourceCoefficientReplacement d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  a.approximation.operator volume * a.kind.operator Ω τ hτ

theorem SourceCoefficientReplacement.operator_sub (a : SourceCoefficientReplacement d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    a.originalOperator Ω τ hτ - a.approximationOperator Ω τ hτ =
      (boundedSymbolSub a.original a.approximation).operator volume * a.kind.operator Ω τ hτ := by
  rw [boundedSymbolSub_operator, sub_mul]
  rfl

theorem sourceCoefficientReplacement_operator_sum (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List (SourceCoefficientReplacement d)) :
    (as.map (fun a => a.originalOperator Ω τ hτ)).prod -
      (as.map (fun a => a.approximationOperator Ω τ hτ)).prod =
        (coefficientReplacementTerms (fun a => a.originalOperator Ω τ hτ)
          (fun a => a.approximationOperator Ω τ hτ) as).sum :=
  (coefficientReplacementTerms_sum _ _ as).symm

theorem sourceCoefficientReplacement_free_sum (as : List (SourceCoefficientReplacement d))
    (ξ : Point d) :
    (as.map (fun a => a.original.symbol ξ)).prod -
      (as.map (fun a => a.approximation.symbol ξ)).prod =
        (coefficientReplacementTerms (fun a => a.original.symbol ξ)
          (fun a => a.approximation.symbol ξ) as).sum :=
  (coefficientReplacementTerms_sum _ _ as).symm

end HighDimensionalNeumannPolya
