module

public import HighDimensionalNeumannPolya.GridSymbolControl
public import HighDimensionalNeumannPolya.GridTrialComparison

/-! Polynomial commutator growth through the literal row products.
The factors are contractions, so only their number is lost. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}

theorem gridBracket_product_trace {x z : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hz : ∀ i, |z i| ≤ 1) :
    traceNorm (gridBracket b P (fun i => x i*z i)) ≤
      traceNorm (gridBracket b P x) + traceNorm (gridBracket b P z) := by
  rw [gridBracket_product]
  exact (finiteTrace_add _ _).trans (add_le_add
    ((finiteTrace_right _ _).trans (mul_le_of_le_one_left (traceNorm_nonneg _)
      (basisDiag_norm _ zero_le_one hz)))
    ((finiteTrace_left _ _).trans (mul_le_of_le_one_left (traceNorm_nonneg _)
      (basisDiag_norm _ zero_le_one hx))))

namespace GridSymbolControl
variable (h : GridSymbolControl b y P S)
include h

theorem signed (q : PrimaryAngularStep d) :
    TraceSymbol d 6 S P (basisDiag b (signedPrimaryCoordinate q ∘ y)) := by
  have ht := h.axis q.1
  by_cases hq : q.2
  · simpa only [Function.comp_def,signedPrimaryCoordinate,hq,↓reduceIte,gridAxis] using! ht
  simp only [Function.comp_def,signedPrimaryCoordinate,ite_eq_right hq]
  constructor
  · refine ht.op.mono (norm_nonneg _) (basisDiag_norm b (norm_nonneg _) ?_)
    intro i
    rw [abs_neg]
    exact basisDiag_le_norm b (gridAxis y q.1) i
  · change PowerCap _ _ _ (traceNorm (gridBracket b P (fun i => -gridAxis y q.1 i)))
    rw [gridBracket_negative_trace]
    exact ht.comm

theorem rise (q : PrimaryAngularStep d) :
    TraceSymbol d 11 S P (basisDiag b (primaryAngularRise ∘ signedPrimaryCoordinate q ∘ y)) :=
  (h.signed q).step h.transition (a:=48) (c:=3)
    (by rw [abs_of_pos (by norm_num)]; linarith only [h.large]) (by rw [abs_of_pos (by norm_num)]; linarith only [h.large])

theorem fall (q : PrimaryAngularStep d) :
    TraceSymbol d 12 S P (basisDiag b (primaryAngularFall ∘ signedPrimaryCoordinate q ∘ y)) := by
  have hk := (h.signed q).step h.transition (a:=24) (c:=3)
    (by rw [abs_of_pos (by norm_num)]; linarith only [h.large]) (by rw [abs_of_pos (by norm_num)]; linarith only [h.large])
  have hu := h.const (u:=1) (by rw [abs_of_pos (by norm_num)]; linarith only [h.two])
  have hv := hu.sub hk
  rw [basisDiag_sub] at hv
  exact hv

theorem low_trace (qs : List (PrimaryAngularStep d)) :
    traceNorm (gridBracket b P (primaryLowPrefix qs ∘ y)) ≤ qs.length * ((d:ℝ)^12*S) := by
  induction qs with
  | nil => simp [Function.comp_def,primaryLowPrefix,gridBracket]
  | cons q qs ih =>
    have hx (i : ι) : |primaryAngularFall (signedPrimaryCoordinate q (y i))| ≤ 1 := by
      rw [abs_of_nonneg (primaryAngularFall_nonneg _)]
      exact primaryAngularFall_le_one _
    have hz (i : ι) : |primaryLowPrefix qs (y i)| ≤ 1 :=
      (abs_of_nonneg (primaryLowPrefix_bounds qs (y i)).1).le.trans
        (primaryLowPrefix_bounds qs (y i)).2
    exact (gridBracket_product_trace hx hz).trans ((add_le_add (h.fall q).comm.bound ih).trans_eq
      (by rw [List.length_cons,Nat.cast_add,Nat.cast_one]; ring))

end GridSymbolControl
end HighDimensionalNeumannPolya
