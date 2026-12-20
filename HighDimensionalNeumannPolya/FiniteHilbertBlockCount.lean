module

public import HighDimensionalNeumannPolya.FiniteHilbertColumns
public import HighDimensionalNeumannPolya.FiniteSpectralCountBasis
public import Mathlib.Data.Fintype.BigOperators

/-!
The strict negative spectral count of any finite diagonal Hilbert
block family is the sum of its actual component counts.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]

theorem finiteHilbertDiagonal_selfAdjoint (A : ∀ i, H i →L[ℂ] H i)
    (hA : ∀ i, IsSelfAdjoint (A i)) :
    IsSelfAdjoint (finiteHilbertDiagonal A) := by
  change (finiteHilbertDiagonal A).adjoint = _
  rw [finiteHilbertDiagonal_adjoint]
  congr 1
  funext i
  exact (hA i).adjoint_eq

variable [∀ i, FiniteDimensional ℂ (H i)]

theorem finiteMatrixNegativeCount_finiteHilbertDiagonal
    (A : ∀ i, H i →L[ℂ] H i) (hA : ∀ i, IsSelfAdjoint (A i)) :
    finiteMatrixNegativeCount (finiteHilbertDiagonal A) =
      ∑ i, finiteMatrixNegativeCount (A i) := by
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
  rw [finiteMatrixNegativeCount_eq_eigenbasis_card _ (finiteHilbertDiagonal_selfAdjoint A hA)
    (Pi.orthonormalBasis b) (fun k => ν k.1 k.2) hdiag]
  have hc (i : ι) := finiteMatrixNegativeCount_eq_eigenbasis_card
    (A i) (hA i) (b i) (ν i) (hb i)
  simp_rw [hc]
  rw [← Finset.univ_sigma_univ, Finset.filter_sigma, Finset.card_sigma]

end HighDimensionalNeumannPolya
