module

public import HighDimensionalNeumannPolya.FiniteRectangularBlock
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Orthogonal splitting of an invariant subspace gives an actual upper
triangular operator block. Its characteristic polynomial factors.
-/

@[expose] public noncomputable section

open Module
open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem finitePairBlock_toMatrix
    (b : OrthonormalBasis ι ℂ H) (c : OrthonormalBasis κ ℂ K)
    (A : H →L[ℂ] H) (B : K →L[ℂ] H) (C : H →L[ℂ] K) (D : K →L[ℂ] K) :
    LinearMap.toMatrix (b.prod c).toBasis (b.prod c).toBasis
      (finitePairBlock A B C D).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap)
        (LinearMap.toMatrix c.toBasis b.toBasis B.toLinearMap)
        (LinearMap.toMatrix b.toBasis c.toBasis C.toLinearMap)
        (LinearMap.toMatrix c.toBasis c.toBasis D.toLinearMap) := by
  ext i j
  cases i <;> cases j <;>
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.prod_apply, Matrix.fromBlocks]

variable [CompleteSpace H] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

omit [CompleteSpace H] [CompleteSpace K] in
theorem finitePairUpperBlock_charpoly
    (A : H →L[ℂ] H) (B : K →L[ℂ] H) (D : K →L[ℂ] K) :
    (finitePairBlock A B 0 D).toLinearMap.charpoly =
      A.toLinearMap.charpoly * D.toLinearMap.charpoly := by
  classical
  let b := stdOrthonormalBasis ℂ H
  let c := stdOrthonormalBasis ℂ K
  rw [← LinearMap.charpoly_toMatrix _ (b.prod c).toBasis, finitePairBlock_toMatrix]
  simp only [ContinuousLinearMap.toLinearMap_zero, map_zero,
    Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix]

variable (A : H →L[ℂ] H) (S : Submodule ℂ H)

def finiteOrthogonalCompression : S →L[ℂ] S :=
  S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)

omit [CompleteSpace H] in
theorem finiteInvariant_orthogonalBlock
    (hS : ∀ v ∈ S, A v ∈ S) :
    S.orthogonalDecomposition.toContinuousLinearMap.comp
      (A.comp S.orthogonalDecomposition.symm.toContinuousLinearMap) =
      finitePairBlock (finiteOrthogonalCompression A S)
        (S.orthogonalProjectionOnto.comp (A.comp Sᗮ.subtypeL)) 0
        (finiteOrthogonalCompression A Sᗮ) := by
  ext v
  apply hilbertPair_ext
  · simp [finiteOrthogonalCompression,
      Submodule.orthogonalDecomposition_symm_apply, map_add]
  · simp [finiteOrthogonalCompression,
      Submodule.orthogonalDecomposition_symm_apply, map_add, hS _ v.fst.property]

omit [CompleteSpace H] in
theorem finiteInvariant_charpoly_factor (hS : ∀ v ∈ S, A v ∈ S) :
    A.toLinearMap.charpoly =
      (finiteOrthogonalCompression A S).toLinearMap.charpoly *
        (finiteOrthogonalCompression A Sᗮ).toLinearMap.charpoly := by
  have h := congrArg (fun T : HilbertPair S Sᗮ →L[ℂ] HilbertPair S Sᗮ =>
    T.toLinearMap.charpoly) (finiteInvariant_orthogonalBlock A S hS)
  have hc : (S.orthogonalDecomposition.toContinuousLinearMap.comp
      (A.comp S.orthogonalDecomposition.symm.toContinuousLinearMap)).toLinearMap =
      S.orthogonalDecomposition.toLinearEquiv.conj A.toLinearMap := rfl
  rw [hc, LinearEquiv.charpoly_conj, finitePairUpperBlock_charpoly] at h
  exact h

omit [CompleteSpace H] in
theorem finiteInvariant_compression_square (hS : ∀ v ∈ S, A v ∈ S) :
    finiteOrthogonalCompression (A ^ 2) Sᗮ =
      (finiteOrthogonalCompression A Sᗮ) ^ 2 := by
  apply ContinuousLinearMap.ext
  intro v
  have he := S.starProjection_add_starProjection_orthogonal (A v)
  have hz : Sᗮ.orthogonalProjectionOnto (A (S.starProjection (A v))) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (S.le_orthogonal_orthogonal (hS _ (S.orthogonalProjectionOnto (A v)).property))
  have hm := congrArg (fun w => Sᗮ.orthogonalProjectionOnto (A w)) he
  simp only [map_add] at hm
  rw [hz, zero_add] at hm
  change Sᗮ.orthogonalProjectionOnto (A (A v)) =
    Sᗮ.orthogonalProjectionOnto (A (Sᗮ.orthogonalProjectionOnto (A v)))
  simpa only [Submodule.starProjection_apply] using hm.symm

end HighDimensionalNeumannPolya
