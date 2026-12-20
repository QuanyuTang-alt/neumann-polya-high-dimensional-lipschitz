module

public import HighDimensionalNeumannPolya.CoordinateMask

/-! Trace norm of the part of a coordinate commutator retained
by the three matching blocks. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) (A : H →L[ℂ] H)
  {ψ : ℝ → ℝ} {L h : ℝ} {n : ℤ}

def binDifference (ψ : ℝ → ℝ) (h : ℝ) (n : ℤ) (i : ι) :=
  ψ (x i) - ψ (((coordBin h (x i) + n : ℤ):ℝ)*h)

omit [FiniteDimensional ℂ H] in
theorem binMatch_bracket (ψ : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    binMatch b x h (gridBracket b A (ψ ∘ x)) n =
      binMatch b x h (basisDiag b (binDifference x ψ h 0) * A -
        A * basisDiag b (binDifference x ψ h n)) n := by
  apply gridEntry_ext b
  intro i j
  rw [binMatch_entry,binMatch_entry]
  split
  · rename_i he
    have hi : coordBin h (x i) = coordBin h (x j) + n := by omega
    rw [gridEntry_bracket,gridEntry_sub,gridEntry_left,gridEntry_right]
    simp only [Function.comp_apply,binDifference,hi,add_zero,Complex.ofReal_sub]
    ring
  · rfl

omit [FiniteDimensional ℂ H] in
theorem binDifference_norm (hh : 0 < h) (hl : 0 ≤ L)
    (hp : ∀ u v, |ψ u - ψ v| ≤ L*|u-v|) (hn : n ∈ binOffsets) :
    ‖basisDiag b (binDifference x ψ h n)‖ ≤ L*(2*h) := by
  apply basisDiag_norm b (by positivity)
  intro i
  exact (hp _ _).trans (mul_le_mul_of_nonneg_left (coordBin_shift hh _ hn) hl)

theorem binMatch_bracket_trace (hh : 0 < h) (hl : 0 ≤ L)
    (hp : ∀ u v, |ψ u - ψ v| ≤ L*|u-v|) (hn : n ∈ binOffsets) :
    traceNorm (binMatch b x h (gridBracket b A (ψ ∘ x)) n) ≤ 4*L*h*traceNorm A := by
  rw [binMatch_bracket,binMatch]
  apply (matchingBlocks_trace _ _ _ _).trans
  apply (finiteTrace_sub _ _).trans
  have h₁ := (finiteTrace_left A (basisDiag b (binDifference x ψ h 0))).trans
    (mul_le_mul_of_nonneg_right (binDifference_norm b x hh hl hp (by decide : 0 ∈ binOffsets))
      (traceNorm_nonneg _))
  have h₂ := (finiteTrace_right A (basisDiag b (binDifference x ψ h n))).trans
    (mul_le_mul_of_nonneg_right (binDifference_norm b x hh hl hp hn) (traceNorm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem nearMask_bracket_trace (hh : 0 < h) (hl : 0 ≤ L)
    (hp : ∀ u v, |ψ u - ψ v| ≤ L*|u-v|) :
    traceNorm (nearMask b x h (gridBracket b A (ψ ∘ x))) ≤ 12*L*h*traceNorm A := by
  apply (traceNorm_finiteSum _ _).trans
  apply (Finset.sum_le_sum (fun n hn => binMatch_bracket_trace b x A hh hl hp hn)).trans
  rw [Finset.sum_const,binOffsets_card,nsmul_eq_mul]
  apply le_of_eq
  norm_num
  ring

end HighDimensionalNeumannPolya
