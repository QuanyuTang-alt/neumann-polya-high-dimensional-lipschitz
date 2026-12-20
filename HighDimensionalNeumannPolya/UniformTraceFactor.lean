module

public import HighDimensionalNeumannPolya.UniformTrace

/-! Simultaneous, translation-independent polar columns, without a
loss from the number of terms in the expansion. -/

@[expose] public noncomputable section
open Set
namespace HighDimensionalNeumannPolya
variable {P H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {s : Set P} {E : P → H →L[ℂ] H} {u : ℝ}
  {ι : Type} [Fintype ι]

abbrev Copies (ι H : Type) [NormedAddCommGroup H] := PiLp 2 (fun _ : ι => H)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem scalarCopies_norm {c : ι → ℂ} (h : ∀ i, ‖c i‖ ≤ 1) :
    ‖(finiteHilbertDiagonal fun i => c i • (1 : H →L[ℂ] H))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [finiteHilbertDiagonal_apply,smul_apply,one_apply_eq_self,norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (h i)) _

theorem finiteHilbertColumnSum_hs (C : ι → H →L[ℂ] H) :
    hilbertSchmidtNorm (finiteHilbertColumnSum C)^2 = ∑ i, hilbertSchmidtNorm (C i)^2 := by
  simp_rw [hilbertSchmidtNorm_sq]
  rw [finiteHilbertColumnSum_hilbertSchmidtSq, ENNReal.toReal_sum
    (fun i _ => (isHilbertSchmidt_of_finiteDimensional_domain _).ne)]

omit [FiniteDimensional ℂ H] in
theorem scalarCopies_factor (Z : ι → H →L[ℂ] H) (c : ι → ℂ) :
    (finiteHilbertColumnSum (fun i => polarSquareFirstColumn (Z i))).comp
      ((finiteHilbertDiagonal fun i => c i • (1 : H →L[ℂ] H)).comp
        (finiteHilbertColumnSum fun i => polarSquareSecondColumn (Z i)).adjoint) =
      ∑ i, c i • Z i := by
  ext x
  simp only [ContinuousLinearMap.comp_apply,finiteHilbertColumnSum_apply,
    finiteHilbertDiagonal_apply,finiteHilbertColumnSum_adjoint_apply,smul_apply,
    one_apply_eq_self,map_smul,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun D : H →L[ℂ] H => c i • D x)
    (polarSquareFirstColumn_mul_second_adjoint (Z i))

theorem UniformTrace.factor (h : UniformTrace s E u) :
    ∃ (ι : Type) (_ : Fintype ι) (X Y : Copies ι H →L[ℂ] H)
      (V : P → Copies ι H →L[ℂ] Copies ι H),
      hilbertSchmidtNorm X^2 ≤ u ∧ hilbertSchmidtNorm Y^2 ≤ u ∧
      (∀ p ∈ s, ‖V p‖ ≤ 1) ∧ ∀ p ∈ s, E p = X.comp ((V p).comp Y.adjoint) := by
  obtain ⟨I,hI,Z,c,hz,hc,he⟩ := h
  refine ⟨I,hI,finiteHilbertColumnSum (fun i => polarSquareFirstColumn (Z i)),
    finiteHilbertColumnSum (fun i => polarSquareSecondColumn (Z i)),
    fun x => finiteHilbertDiagonal (fun i => c i x • (1 : H →L[ℂ] H)),?_,?_,?_,?_⟩
  · simpa only [finiteHilbertColumnSum_hs,polarSquareFirstColumn_hilbertSchmidtNorm_sq] using hz
  · simpa only [finiteHilbertColumnSum_hs,polarSquareSecondColumn_hilbertSchmidtNorm_sq] using hz
  · exact fun p hp => scalarCopies_norm (fun i => hc i p hp)
  · exact fun p hp => (he p hp).trans (scalarCopies_factor Z (fun i => c i p)).symm

end HighDimensionalNeumannPolya
