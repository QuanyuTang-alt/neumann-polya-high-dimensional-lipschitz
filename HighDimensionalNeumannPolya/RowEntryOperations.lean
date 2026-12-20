module

public import HighDimensionalNeumannPolya.RowTable
public import HighDimensionalNeumannPolya.FiniteInclusiveSpectralCount

/-! Multiplication of block matrices and additivity of the inclusive
spectral count. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
section
variable {ρ H : Type} [Fintype ρ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A B : Copies ρ H →L[ℂ] Copies ρ H) (i j : ρ)

theorem rowEntry_ext {A B : Copies ρ H →L[ℂ] Copies ρ H}
    (he : ∀ i j, rowEntry A i j = rowEntry B i j) : A = B :=
  (table_rowEntry A).symm.trans ((congrArg table (funext (fun i => funext (he i)))).trans
    (table_rowEntry B))

theorem rowEntry_mul :
    rowEntry (A*B) i j = ∑ k, rowEntry A i k * rowEntry B k j := by
  ext x
  rw [sum_apply]
  exact rowEntry_apply A (B ((PiLp.proj 2 (fun _ : ρ => H) j :
    Copies ρ H →L[ℂ] H).adjoint x)) i

theorem rowEntry_add : rowEntry (A+B) i j = rowEntry A i j + rowEntry B i j := by
  ext x
  simp [rowEntry,add_apply]

theorem rowEntry_sub : rowEntry (A-B) i j = rowEntry A i j - rowEntry B i j := by
  ext x
  simp [rowEntry,sub_apply]

variable [DecidableEq ρ]

theorem rowEntry_diagonal (W : ρ → H →L[ℂ] H) :
    rowEntry (finiteHilbertDiagonal (E:=fun _ : ρ => H) (F:=fun _ : ρ => H) W) i j =
      if i=j then W i else 0 := by
  ext x
  rw [rowEntry,← finiteHilbertSlot_adjoint (E:=fun _ : ρ => H) j,
    ContinuousLinearMap.adjoint_adjoint]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

theorem rowEntry_one : rowEntry (1 : Copies ρ H →L[ℂ] Copies ρ H) i j =
    if i=j then 1 else 0 := by
  have he : (1 : Copies ρ H →L[ℂ] Copies ρ H) =
      finiteHilbertDiagonal (E:=fun _ : ρ => H) (F:=fun _ : ρ => H) (fun _ => 1) := by ext x k; rfl
  rw [he,rowEntry_diagonal]

end

variable {ι : Type} [Fintype ι] {H : ι → Type}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]

variable [∀ i, FiniteDimensional ℂ (H i)]

theorem finiteInclusiveBlockCount
    (A : ∀ i, H i →L[ℂ] H i) (hA : ∀ i, IsSelfAdjoint (A i)) :
    finiteMatrixNegativeCountWithInclusion true (finiteHilbertDiagonal A) =
      ∑ i, finiteMatrixNegativeCountWithInclusion true (A i) := by
  classical
  let b (i : ι) := (hA i).isSymmetric.eigenvectorBasis rfl
  let ν (i : ι) := finiteSelfAdjointEigenvalues (A i) (hA i)
  have hb (i : ι) (j) : A i (b i j) = (ν i j : ℂ) • b i j :=
    (hA i).isSymmetric.apply_eigenvectorBasis rfl j
  have hdiag (k : Σ i, Fin (Module.finrank ℂ (H i))) :
      finiteHilbertDiagonal A (Pi.orthonormalBasis b k) =
        (ν k.1 k.2 : ℂ) • Pi.orthonormalBasis b k := by
    apply PiLp.ext
    intro i
    rw [Pi.orthonormalBasis_apply]
    by_cases hi : i = k.1
    · subst i
      simpa only [finiteHilbertDiagonal_apply, PiLp.single_eq_same, PiLp.smul_apply]
        using hb k.1 k.2
    · simp [finiteHilbertDiagonal_apply, hi]
  rw [finiteMatrixNegativeCountWithInclusion_eq_eigenbasis_card _ (finiteHilbertDiagonal_selfAdjoint A hA)
    (Pi.orthonormalBasis b) (fun k => ν k.1 k.2) hdiag]
  have hc (i : ι) := finiteMatrixNegativeCountWithInclusion_eq_eigenbasis_card
    (A i) (hA i) (b i) (ν i) (hb i)
  simp_rw [hc]
  rw [← Finset.univ_sigma_univ, Finset.filter_sigma, Finset.card_sigma]

end HighDimensionalNeumannPolya
