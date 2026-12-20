module

public import HighDimensionalNeumannPolya.HilbertRowCut
public import HighDimensionalNeumannPolya.AverageSchur
public import HighDimensionalNeumannPolya.SymmetricPolarColumns

/-! From estimates for individual rectangular entries to the count
of the coupled family, with all dependence on the row count explicit. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
  {ι : Type} [Fintype ι] {H : ι → Type}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
  {A : ∀ i, P → H i →L[ℂ] H i} {u T : ℝ}

def interactionRow (D : PiLp 2 H →L[ℂ] PiLp 2 H) (i : ι) :=
  rowColumn (symmetricColumns D) i

theorem interactionRow_hs (D : PiLp 2 H →L[ℂ] PiLp 2 H) :
    ∑ i, hilbertSchmidtNorm (interactionRow D i)^2 = traceNorm D := by
  exact (finiteHilbertRows_hilbertSchmidtNorm_sq (symmetricColumns D)).symm.trans
    (symmetricColumns_hs D)

set_option maxHeartbeats 1200000 in
theorem hilbert_row_comparison (q : Bool) (h : ∀ i, WeakCompression μ (A i) u)
    (ha : ∀ i, ∀ᵐ x ∂μ, IsUnit (A i x))
    {D : PiLp 2 H →L[ℂ] PiLp 2 H} (hd : IsSelfAdjoint D)
    (ht : 1 ≤ T) {v : ι → ι → ℝ}
    (hc : ∀ i j, AverageCap μ (fun x => inverseLink (A i x) (A j x)
      (interactionRow D i) (rowEntry D i j) (interactionRow D j)) (v i j)) :
    (∫ x, |(finiteMatrixNegativeCountWithInclusion q (rowFamily A x - D) : ℝ) -
      ∑ i, (finiteMatrixNegativeCount (A i x) : ℝ)| ∂μ) ≤
        2*u*T⁻¹*traceNorm D + (((Fintype.card ι:ℝ)+1)*T)^2 * (∑ i, ∑ j, v i j) := by
  let C := symmetricColumns D
  let J := (finitePairSwap : HilbertPair (PiLp 2 H) (PiLp 2 H) →L[ℂ] HilbertPair (PiLp 2 H) (PiLp 2 H))
  have he : C.comp (J.comp C.adjoint) = D := symmetricColumns_factor hd
  have he' (x : P) : (finiteMatrixNegativeCount (rowFamily A x):ℝ) =
      ∑ i, (finiteMatrixNegativeCount (A i x) : ℝ) := by
    rw [rowFamily, finiteMatrixNegativeCount_finiteHilbertDiagonal _ (fun i => (h i).self x),
      Nat.cast_sum]
  have hu : 1 ≤ ((Fintype.card ι:ℝ)+1)*T :=
    one_le_mul_of_one_le_of_one_le (by simp) ht
  have hcap : AverageCap μ (fun x => compressedResolvent (rowFamily A x) C * J *
      compressedResolvent (rowFamily A x) C) (∑ i, ∑ j, v i j) := by
    have hs := AverageCap.sum Finset.univ
      (fun i x => ∑ j, inverseLink (A i x) (A j x)
        (interactionRow D i) (rowEntry D i j) (interactionRow D j))
      (u:=fun i => ∑ j, v i j) (fun i _ => AverageCap.sum Finset.univ
        (fun j x => inverseLink (A i x) (A j x)
          (interactionRow D i) (rowEntry D i j) (interactionRow D j))
        (u:=v i) (fun j _ => hc i j))
    refine hs.congr ?_
    filter_upwards [ae_all_iff.mpr ha] with x hx
    have hy := compressedResolvent_diagonal_link _ hx C J
    dsimp only at hy
    rw [he] at hy
    exact hy.symm
  have hb := averaged_schur q C (fun x => finiteHilbertDiagonal_selfAdjoint
    (fun i => A i x) (fun i => (h i).self x)) (rowFamily_regular ha) finitePairSwap_selfAdjoint
    finitePairSwap_square hu (rowFamily_cut h ha C ht) hcap
  change (∫ x, |(finiteMatrixNegativeCountWithInclusion q
    (rowFamily A x - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount
      (rowFamily A x)| ∂μ) ≤ _ at hb
  simp_rw [he,he'] at hb
  exact hb.trans_eq (by rw [show hilbertSchmidtNorm C^2 = traceNorm D from symmetricColumns_hs D])

end HighDimensionalNeumannPolya
