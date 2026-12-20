module

public import HighDimensionalNeumannPolya.FiniteSchurNullity

/-!
The actual kernel has the zero eigenvectors as a basis. Consequently
inclusive negative counts complement strict positive counts, and
the same single rank cost applies to inclusive truncation.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K] [Fintype ι]

omit [FiniteDimensional ℂ K] in
theorem finiteKernel_eq_span_eigenbasis
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A)
    (b : OrthonormalBasis ι ℂ K) (ν : ι → ℝ)
    (hb : ∀ i, A (b i) = (ν i : ℂ) • b i) :
    A.ker = Submodule.span ℂ (Set.range fun i : {i : ι // ν i = 0} => b i.val) := by
  classical
  let S := Submodule.span ℂ (Set.range fun i : {i : ι // ν i = 0} => b i.val)
  apply le_antisymm
  · intro x hx
    change A x = 0 at hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : ν i = 0
    · exact S.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · have he := hA.isSymmetric (b i) x
      change ⟪A (b i), x⟫_ℂ = ⟪b i, A x⟫_ℂ at he
      rw [hb i, hx, inner_smul_left, inner_zero_right] at he
      have hc : b.repr x i = 0 := by
        rw [b.repr_apply_apply]
        exact (mul_eq_zero.mp he).resolve_left (by simpa using hi)
      simp only [hc, zero_smul, Submodule.zero_mem]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change A (b i.val) = 0
    rw [hb i.val, i.prop, Complex.ofReal_zero, zero_smul]

omit [FiniteDimensional ℂ K] in
theorem finiteKernelDimension_eq_eigenbasis_card
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A)
    (b : OrthonormalBasis ι ℂ K) (ν : ι → ℝ)
    (hb : ∀ i, A (b i) = (ν i : ℂ) • b i) :
    Module.finrank ℂ A.ker = (Finset.univ.filter fun i => ν i = 0).card := by
  classical
  rw [finiteKernel_eq_span_eigenbasis A hA b ν hb]
  have hi : LinearIndependent ℂ (fun i : {i : ι // ν i = 0} => b i.val) := by
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis] using
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hi]
  simp [Fintype.card_subtype]

theorem finiteMatrixNegativeCountWithInclusion_eq_eigenbasis_card
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A)
    (b : OrthonormalBasis ι ℂ K) (ν : ι → ℝ)
    (hb : ∀ i, A (b i) = (ν i : ℂ) • b i) :
    finiteMatrixNegativeCountWithInclusion true A =
      (Finset.univ.filter fun i => ν i ≤ 0).card := by
  classical
  rw [finiteMatrixNegativeCountWithInclusion_eq true A hA,
    finiteMatrixNegativeCount_eq_eigenbasis_card A hA b ν hb,
    finiteKernelDimension_eq_eigenbasis_card A hA b ν hb]
  simp only [ite_true]
  have hd : Disjoint (Finset.univ.filter fun i => ν i < 0)
      (Finset.univ.filter fun i => ν i = 0) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hi.ne hj
  have hu : (Finset.univ.filter fun i => ν i < 0) ∪
      (Finset.univ.filter fun i => ν i = 0) =
      Finset.univ.filter fun i => ν i ≤ 0 := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_iff_lt_or_eq.symm
  exact (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)

theorem finiteMatrixInclusiveCount_add_opposite_strictCount
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) :
    finiteMatrixNegativeCountWithInclusion true A + finiteMatrixNegativeCount (-A) =
      Module.finrank ℂ K := by
  classical
  let b := hA.isSymmetric.eigenvectorBasis rfl
  let ν := finiteSelfAdjointEigenvalues A hA
  have hb : ∀ i, A (b i) = (ν i : ℂ) • b i :=
    fun i => hA.isSymmetric.apply_eigenvectorBasis rfl i
  have hn : ∀ i, (-A) (b i) = ((-ν i : ℝ) : ℂ) • b i := by
    intro i
    simp only [neg_apply, hb i, Complex.ofReal_neg, neg_smul]
  rw [finiteMatrixNegativeCountWithInclusion_eq_eigenbasis_card A hA b ν hb,
    finiteMatrixNegativeCount_eq_eigenbasis_card (-A) hA.neg b (fun i => -ν i) hn]
  simp only [neg_lt_zero]
  have he := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Module.finrank ℂ K)))) (p := fun i => ν i ≤ 0)
  simpa only [not_le, Finset.card_univ, Fintype.card_fin] using he

theorem finiteMatrixInclusiveCount_abs_difference_le_rank
    (A B : K →L[ℂ] K) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    |(finiteMatrixNegativeCountWithInclusion true B : ℝ) -
        finiteMatrixNegativeCountWithInclusion true A| ≤
      (Module.finrank ℂ (B - A).range : ℝ) := by
  have heA := finiteMatrixInclusiveCount_add_opposite_strictCount A hA
  have heB := finiteMatrixInclusiveCount_add_opposite_strictCount B hB
  have hrA : (finiteMatrixNegativeCountWithInclusion true A : ℝ) +
      finiteMatrixNegativeCount (-A) = Module.finrank ℂ K := by exact_mod_cast heA
  have hrB : (finiteMatrixNegativeCountWithInclusion true B : ℝ) +
      finiteMatrixNegativeCount (-B) = Module.finrank ℂ K := by exact_mod_cast heB
  have he : (finiteMatrixNegativeCountWithInclusion true B : ℝ) -
      finiteMatrixNegativeCountWithInclusion true A =
      (finiteMatrixNegativeCount (-A) : ℝ) - finiteMatrixNegativeCount (-B) := by linarith
  rw [he, abs_sub_comm]
  have hb := finiteMatrixNegativeCount_abs_difference_le_rank (-A) (-B) hA.neg hB.neg
  have hd : (-B - -A).range = (B - A).range := by
    have hop : -B - -A = -(B - A) := by abel
    rw [hop]
    exact LinearMap.range_neg _
  rw [hd] at hb
  exact hb

theorem finiteMatrixCountWithInclusion_abs_difference_le_rank
    (inclusive : Bool) (A B : K →L[ℂ] K) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    |(finiteMatrixNegativeCountWithInclusion inclusive B : ℝ) -
        finiteMatrixNegativeCountWithInclusion inclusive A| ≤
      (Module.finrank ℂ (B - A).range : ℝ) := by
  cases inclusive
  · exact finiteMatrixNegativeCount_abs_difference_le_rank A B hA hB
  · exact finiteMatrixInclusiveCount_abs_difference_le_rank A B hA hB

end HighDimensionalNeumannPolya
