module

public import HighDimensionalNeumannPolya.FiniteRectangularBlock
public import HighDimensionalNeumannPolya.PolarSquareColumns

/-!
The actual two-slot polar factorization of a rectangular off-diagonal
interaction. The slot exchange is a self-adjoint involution. Its
column costs have the exact directed-block nuclear sum.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators
open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H K V W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def finitePairDiagonalMap (A : H →L[ℂ] V) (B : K →L[ℂ] W) :
    HilbertPair H K →L[ℂ] HilbertPair V W :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm.toContinuousLinearMap.comp
    ((A.comp (WithLp.fstL 2 ℂ H K)).prod (B.comp (WithLp.sndL 2 ℂ H K)))

@[simp] theorem finitePairDiagonalMap_fst
    (A : H →L[ℂ] V) (B : K →L[ℂ] W) (v : HilbertPair H K) :
    (finitePairDiagonalMap A B v).fst = A v.fst := rfl

@[simp] theorem finitePairDiagonalMap_snd
    (A : H →L[ℂ] V) (B : K →L[ℂ] W) (v : HilbertPair H K) :
    (finitePairDiagonalMap A B v).snd = B v.snd := rfl

def finitePairSwap : HilbertPair H H →L[ℂ] HilbertPair H H :=
  finitePairBlock 0 1 1 0

theorem finitePairSwap_square :
    (finitePairSwap : HilbertPair H H →L[ℂ] HilbertPair H H) *
      finitePairSwap = 1 := by
  ext v
  apply hilbertPair_ext <;> simp [finitePairSwap]

variable [CompleteSpace H] [CompleteSpace K] [CompleteSpace V] [CompleteSpace W]

theorem finitePairDiagonalMap_adjoint (A : H →L[ℂ] V) (B : K →L[ℂ] W) :
    (finitePairDiagonalMap A B).adjoint = finitePairDiagonalMap A.adjoint B.adjoint := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪A w.fst, v.fst⟫_ℂ + ⟪B w.snd, v.snd⟫_ℂ =
    ⟪w.fst, A.adjoint v.fst⟫_ℂ + ⟪w.snd, B.adjoint v.snd⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

theorem finitePairSwap_selfAdjoint :
    IsSelfAdjoint (finitePairSwap : HilbertPair H H →L[ℂ] HilbertPair H H) := by
  change (finitePairBlock (0 : H →L[ℂ] H) (1 : H →L[ℂ] H) 1 0).adjoint = _
  rw [finitePairBlock_adjoint]
  simp [ContinuousLinearMap.adjoint_one, finitePairSwap]

def finitePolarInteractionColumns (D : K →L[ℂ] H) :
    HilbertPair K K →L[ℂ] HilbertPair H K :=
  finitePairDiagonalMap (polarSquareFirstColumn D) (polarSquareSecondColumn D)

theorem finitePolarInteraction_factorization (D : K →L[ℂ] H) :
    (finitePolarInteractionColumns D).comp
        (finitePairSwap.comp (finitePolarInteractionColumns D).adjoint) =
      finitePairBlock 0 D D.adjoint 0 := by
  have hu := polarSquareFirstColumn_mul_second_adjoint D
  have hv := congrArg ContinuousLinearMap.adjoint hu
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hv
  ext v
  apply hilbertPair_ext
  · simpa [finitePolarInteractionColumns, finitePairDiagonalMap_adjoint, finitePairSwap,
      ContinuousLinearMap.comp_apply] using congrArg (fun T : K →L[ℂ] H => T v.snd) hu
  · simpa [finitePolarInteractionColumns, finitePairDiagonalMap_adjoint, finitePairSwap,
      ContinuousLinearMap.comp_apply] using congrArg (fun T : H →L[ℂ] K => T v.fst) hv

theorem finitePolarInteraction_column_cost (D : K →L[ℂ] H) [SeparableSpace K] :
    hilbertSchmidtNorm (polarSquareFirstColumn D) ^ 2 +
        hilbertSchmidtNorm (polarSquareSecondColumn D) ^ 2 =
      traceNorm D + traceNorm D.adjoint := by
  rw [polarSquareFirstColumn_hilbertSchmidtNorm_sq,
    polarSquareSecondColumn_hilbertSchmidtNorm_sq]
  simp only [traceNorm, nuclearNorm_adjoint]

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

omit [FiniteDimensional ℂ H] in
theorem finiteHilbertSchmidtSq_eq_basis_sum {ι : Type*} [Fintype ι]
    (A : H →L[ℂ] V) (b : OrthonormalBasis ι ℂ H) :
    hilbertSchmidtSq A = ∑ i, ENNReal.ofReal (‖A (b i)‖ ^ 2) := by
  rw [hilbertSchmidtSq_eq_hilbertBasis_tsum A b.toHilbertBasis, tsum_fintype]
  simp only [OrthonormalBasis.coe_toHilbertBasis]

theorem finitePairDiagonalMap_hilbertSchmidtSq (A : H →L[ℂ] V) (B : K →L[ℂ] W) :
    hilbertSchmidtSq (finitePairDiagonalMap A B) = hilbertSchmidtSq A + hilbertSchmidtSq B := by
  classical
  let b := stdOrthonormalBasis ℂ H
  let c := stdOrthonormalBasis ℂ K
  rw [finiteHilbertSchmidtSq_eq_basis_sum _ (b.prod c),
    finiteHilbertSchmidtSq_eq_basis_sum A b, finiteHilbertSchmidtSq_eq_basis_sum B c,
    Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp [OrthonormalBasis.prod_apply, WithLp.prod_norm_sq_eq_of_L2]

omit [FiniteDimensional ℂ H] in
theorem finitePolarInteraction_hilbertSchmidtSq (D : K →L[ℂ] H) :
    hilbertSchmidtSq (finitePolarInteractionColumns D) = nuclearNorm D + nuclearNorm D.adjoint := by
  rw [finitePolarInteractionColumns, finitePairDiagonalMap_hilbertSchmidtSq,
    polarSquareFirstColumn_hilbertSchmidtSq, polarSquareSecondColumn_hilbertSchmidtSq,
    nuclearNorm_adjoint]

end HighDimensionalNeumannPolya
