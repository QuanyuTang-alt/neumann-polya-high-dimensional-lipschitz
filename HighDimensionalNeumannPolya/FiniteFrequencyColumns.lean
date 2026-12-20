module

public import HighDimensionalNeumannPolya.RectangularRank
public import HighDimensionalNeumannPolya.FinitePhysicalSignedLine

/-! Finite frequency columns and the entries of their linked interaction. -/

@[expose] public noncomputable section
open Module
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {ι ι' H K G J : Type} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

def frequencyColumns (b : OrthonormalBasis ι ℂ H) (F : ι → K) : K →L[ℂ] H :=
  (∑ i, InnerProductSpace.rankOne ℂ (F i) (b i)).adjoint

theorem frequencyColumns_adjoint (b : OrthonormalBasis ι ℂ H) (F : ι → K) (i : ι) :
    (frequencyColumns b F).adjoint (b i) = F i := by
  classical
  rw [frequencyColumns, ContinuousLinearMap.adjoint_adjoint, sum_apply,
    Finset.sum_eq_single i]
  · rw [InnerProductSpace.rankOne_apply, b.inner_eq_one, one_smul]
  · intro j _ h
    rw [InnerProductSpace.rankOne_apply, b.inner_eq_zero h, zero_smul]
  · simp

theorem frequencyColumns_inner (b : OrthonormalBasis ι ℂ H) (F : ι → K) (i : ι) (x : K) :
    ⟪b i, frequencyColumns b F x⟫_ℂ = ⟪F i,x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, frequencyColumns_adjoint]

theorem frequencyColumns_recover (b : OrthonormalBasis ι ℂ H) (C : K →L[ℂ] H) :
    frequencyColumns b (fun i => C.adjoint (b i)) = C := by
  unfold frequencyColumns
  rw [← finiteOperator_eq_sum_rankOne b C.adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem frequencyColumns_hs (b : OrthonormalBasis ι ℂ H) (F : ι → K) :
    hilbertSchmidtNorm (frequencyColumns b F) ^ 2 = ∑ i, ‖F i‖ ^ 2 := by
  rw [← hilbertSchmidtNorm_adjoint, finiteHS_sq_sum _ b]
  simp only [frequencyColumns_adjoint]

theorem columnInteraction_hs_entries (b : OrthonormalBasis ι ℂ H)
    (b' : OrthonormalBasis ι' ℂ G) (C : K →L[ℂ] H) (D : J →L[ℂ] G)
    (U : J →L[ℂ] K) :
    hilbertSchmidtNorm (columnInteraction C U D) ^ 2 =
      ∑ i, ∑ j, ‖⟪C.adjoint (b i), U (D.adjoint (b' j))⟫_ℂ‖ ^ 2 := by
  rw [finiteHS_sq_sum _ b', Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← b.sum_sq_norm_inner_right]
  simp only [columnInteraction, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

theorem frequencyColumns_interaction_hs (b : OrthonormalBasis ι ℂ H)
    (b' : OrthonormalBasis ι' ℂ G) (F : ι → K) (F' : ι' → J) (U : J →L[ℂ] K) :
    hilbertSchmidtNorm (columnInteraction (frequencyColumns b F) U
      (frequencyColumns b' F')) ^ 2 =
      ∑ i, ∑ j, ‖⟪F i, U (F' j)⟫_ℂ‖ ^ 2 := by
  rw [columnInteraction_hs_entries b b']
  simp only [frequencyColumns_adjoint]

omit [CompleteSpace H] in
theorem finiteBasisDiagonal_apply_basis (b : OrthonormalBasis ι ℂ H) (m : ι → ℂ) (i : ι) :
    finiteBasisDiagonal b m (b i) = m i • b i := by
  classical
  rw [finiteBasisDiagonal, sum_apply, Finset.sum_eq_single i]
  · rw [smul_apply, InnerProductSpace.rankOne_apply, b.inner_eq_one, one_smul]
  · intro j _ h
    rw [smul_apply, InnerProductSpace.rankOne_apply, b.inner_eq_zero h, zero_smul, smul_zero]
  · simp

omit [CompleteSpace H] in
theorem finiteBasisDiagonal_mul_inverse (b : OrthonormalBasis ι ℂ H)
    (m : ι → ℂ) (hm : ∀ i, m i ≠ 0) :
    finiteBasisDiagonal b m * finiteBasisDiagonal b (fun i => (m i)⁻¹) = 1 := by
  ext x
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, mul_apply_eq_comp, finiteBasisDiagonal_apply_basis,
    smul_smul, inv_mul_cancel₀ (hm _), one_smul, one_apply_eq_self]

omit [CompleteSpace H] in
theorem finiteBasisDiagonal_inverse (b : OrthonormalBasis ι ℂ H)
    (m : ι → ℂ) (hm : ∀ i, m i ≠ 0) :
    Ring.inverse (finiteBasisDiagonal b m) = finiteBasisDiagonal b (fun i => (m i)⁻¹) := by
  have h := finiteBasisDiagonal_mul_inverse b m hm
  have h' := finiteBasisDiagonal_mul_inverse b (fun i => (m i)⁻¹)
    (fun i => inv_ne_zero (hm i))
  simp only [inv_inv] at h'
  let u : (H →L[ℂ] H)ˣ := ⟨_,_,h,h'⟩
  exact Ring.inverse_unit u

end HighDimensionalNeumannPolya
