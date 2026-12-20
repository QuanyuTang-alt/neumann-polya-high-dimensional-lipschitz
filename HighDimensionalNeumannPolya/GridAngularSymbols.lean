module

public import HighDimensionalNeumannPolya.GridAngularTrace

/-! Actual diagonal weights and entries of the output conjugation
inherit trace-commutator bounds polynomial in the dimension. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}

theorem signedSteps_length (d : ℕ) : (signedSteps d).length = 2*d := by
  rw [signedSteps,primarySignedSteps_length,List.length_finRange]

namespace GridSymbolControl
variable (h : GridSymbolControl b y P S)
include h

set_option maxHeartbeats 650000 in
theorem output (i : SignedSlot d) :
    TraceSymbol d 15 S P (gridOutput b y (signedSteps d) i) := by
  let qs : List (PrimaryAngularStep d) := primaryRowPrefix (signedSteps d) i
  have hl : (qs.length:ℝ) ≤ 2*d := by
    have ht : qs.length ≤ 2*d := by
      unfold qs
      rw [primaryRowPrefix_length]
      exact (primaryRowPosition_le _ i).trans_eq (signedSteps_length d)
    exact_mod_cast ht
  have hu : (qs.length:ℝ)+1 ≤ (d:ℝ)^3 := by
    have hh := h.large
    exact (show (qs.length:ℝ)+1 ≤ (d:ℝ)^2 by nlinarith).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ (d:ℝ)) (by decide))
  constructor
  · exact ((PowerCap.unit h.two zero_le_one).mono (norm_nonneg _) (basisDiag_norm b zero_le_one
      fun a => primaryOutputWeight_norm_le _ i (y a))).raise (by decide)
  · apply TraceCap.of_le h.two
    change traceNorm (gridBracket b P (primaryOutputWeight (signedSteps d) i ∘ y)) ≤ _
    have he : (qs.length+1:ℝ)*((d:ℝ)^12*S) ≤ (d:ℝ)^15*S := by
      refine (mul_le_mul_of_nonneg_right hu (mul_nonneg (by positivity) h.nonneg)).trans_eq ?_
      ring
    refine le_trans ?_ he
    have heq : primaryOutputWeight (signedSteps d) i ∘ y =
        match primaryRowLabel (signedSteps d) i with
        | none => primaryLowPrefix qs ∘ y
        | some q => primaryHighWeight qs q ∘ y := by
      funext a
      rw [Function.comp_apply,primaryOutputWeight_eq_label]
      cases primaryRowLabel (signedSteps d) i <;> rfl
    rw [heq,add_mul,one_mul]
    split
    · exact (h.low_trace qs).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) h.nonneg))
    · rename_i q _
      have hx (a : ι) : |primaryLowPrefix qs (y a)| ≤ 1 :=
        (abs_of_nonneg (primaryLowPrefix_bounds qs (y a)).1).le.trans
          (primaryLowPrefix_bounds qs (y a)).2
      have hz (a : ι) : |primaryAngularRise (signedPrimaryCoordinate q (y a))| ≤ 1 := by
        rw [abs_of_nonneg (primaryAngularRise_nonneg _)]
        exact primaryAngularRise_le_one _
      exact (gridBracket_product_trace (b:=b) (P:=P) hx hz).trans (add_le_add (h.low_trace qs)
        ((h.rise q).comm.raise (by decide : 11 ≤ 12)).bound)

theorem block (i n : SignedSlot d) :
    TraceSymbol d 9 S P (gridRotationBlock b y (signedSteps d) i n) := by
  constructor
  · exact ((PowerCap.unit h.two zero_le_one).mono (norm_nonneg _) (basisDiag_norm b zero_le_one
      fun a => primarySplittingMatrix_entry_norm_le _ (y a) i n)).raise (by decide)
  · have hk (q : PrimaryRotationFactor d) :
        GridSplit b y 1 (gridBracket b P (primaryRotationFactorValue q ∘ y))
          ((d:ℝ)^7*S) 0 0 := by
      have hq := (PowerCap.of_le h.two rotationTraceConstant_nonneg h.rotation).left
        (h.axis q.1.1).comm
      exact GridSplit.small ((gridBracket_factor_trace b y P q).trans hq.bound)
    have hn := (GridSplit.rotationEntry hk le_rfl le_rfl (signedSteps d) i n).trace_bound
    simp only [mul_zero,add_zero] at hn
    have hl : (primaryRowStage (signedSteps d).length i:ℝ) ≤ 2*d := by
      exact_mod_cast (primaryRowStage_le _ i).trans_eq (signedSteps_length d)
    have hv : (primaryRowStage (signedSteps d).length i:ℝ) ≤ (d:ℝ)^2 := by
      nlinarith only [hl,h.large]
    apply TraceCap.of_le h.two
    have hu : 0 ≤ (d:ℝ)^7*S := mul_nonneg (by positivity) h.nonneg
    exact hn.trans ((rotationRowCharge_bound (signedSteps d) i n (fun _ => (d:ℝ)^7*S)
      hu (fun _ => le_rfl)).trans ((mul_le_mul_of_nonneg_right hv hu).trans_eq (by ring)))

end GridSymbolControl
end HighDimensionalNeumannPolya
