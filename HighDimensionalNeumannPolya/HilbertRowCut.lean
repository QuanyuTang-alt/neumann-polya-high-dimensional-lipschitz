module

public import HighDimensionalNeumannPolya.HilbertRowInverse
public import HighDimensionalNeumannPolya.AverageCut

/-! Summing the signed-row estimates. The total charge uses only the
squared Hilbert--Schmidt norm of the original column operator. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
  {ι : Type} [Fintype ι] {H : ι → Type}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K]
  {A : ∀ i, P → H i →L[ℂ] H i} {u T : ℝ}

def rowFamily (A : ∀ i, P → H i →L[ℂ] H i) (x : P) :=
  finiteHilbertDiagonal fun i => A i x

omit [∀ i, FiniteDimensional ℂ (H i)] [IsFiniteMeasure μ] [∀ i, CompleteSpace (H i)] in
theorem rowFamily_regular (ha : ∀ i, ∀ᵐ x ∂μ, IsUnit (A i x)) :
    ∀ᵐ x ∂μ, IsUnit (rowFamily A x) := by
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact (finiteHilbertDiagonal_units _ hx).1

omit [∀ i, FiniteDimensional ℂ (H i)] in
theorem rowFamily_cut (h : ∀ i, WeakCompression μ (A i) u)
    (ha : ∀ i, ∀ᵐ x ∂μ, IsUnit (A i x)) (C : K →L[ℂ] PiLp 2 H) (ht : 1 ≤ T) :
    AverageCut μ (fun x => compressedResolvent (rowFamily A x) C)
      (((Fintype.card ι:ℝ)+1)*T) (2*u*T⁻¹*hilbertSchmidtNorm C^2) := by
  have hp := zero_lt_one.trans_le ht
  have hh := AverageCut.sum Finset.univ
    (fun i x => compressedResolvent (A i x) (rowColumn C i)) (t := fun _ => T)
    (u := fun i => 2*u*T⁻¹*hilbertSchmidtNorm (rowColumn C i)^2)
    (fun i _ => (h i).average_cut (rowColumn C i) hp)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hh
  refine (hh.mono ?_ ?_).congr ?_
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le
  · exact le_of_eq (congrArg (fun z => 2*u*T⁻¹*z)
      (finiteHilbertRows_hilbertSchmidtNorm_sq C).symm)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact (compressedResolvent_diagonal _ hx C).symm

end HighDimensionalNeumannPolya
