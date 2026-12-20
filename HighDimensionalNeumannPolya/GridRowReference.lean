module

public import HighDimensionalNeumannPolya.GridTrialReference
public import HighDimensionalNeumannPolya.GridTrialComparison

/-! Transfer a trial reference through one row of the angular conjugation. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}
variable {W : H →L[ℂ] H} {m : ι → ℝ}

def outputOffset (y : ι → Point d) (m : ι → ℝ) (i : SignedSlot d) :=
  fun j => (primaryOutputWeight (signedSteps d) i (y j))^2 * m j

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridDiagonalTrial_free (i : SignedSlot d) :
    gridDiagonalTrial b y (signedSteps d) (basisDiag b m) i =
      basisDiag b (outputOffset y m i) := by
  let qs := signedSteps d
  let A := gridEndpointTrial b y qs i i (basisDiag b m)
  have he : A = basisDiag b (outputOffset y m i) := by
    simp only [A,gridEndpointTrial,gridOutput,qs,basisDiag_mul,Function.comp_apply]
    congr 1
    ext j
    unfold outputOffset
    ring
  have hx (n : PrimarySlots qs.length) :
      gridRotationBlock b y qs i n * A = A * gridRotationBlock b y qs i n := by
    rw [he,gridRotationBlock,basisDiag_comm]
  change ∑ n, gridRotationBlock b y qs i n * A * gridRotationBlock b y qs i n = _
  simp only [hx]
  rw [show (∑ n, A * gridRotationBlock b y qs i n * gridRotationBlock b y qs i n) =
      A * ∑ n, gridRotationBlock b y qs i n * gridRotationBlock b y qs i n by
    rw [Finset.mul_sum]; simp only [mul_assoc],gridRotation_cross,ite_eq_left rfl,mul_one,he]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridDiagonalTrial_column (i n : SignedSlot d) (W : H →L[ℂ] H) :
    let R := gridRotationBlock b y (signedSteps d) i n
    let O := gridOutput b y (signedSteps d) i
    R * gridEndpointTrial b y (signedSteps d) i i W * R =
      R*O*W*(O*R) := by
  simp only [gridEndpointTrial,mul_assoc]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem signedSlots_cap (hd : 100 ≤ (d:ℝ)) :
    PowerCap d 3 1 (Finset.univ : Finset (SignedSlot d)).card := by
  rw [Finset.card_univ,signedSlots_card]
  push_cast
  have h := PowerCap.of_le (show 2 ≤ (d:ℝ) by linarith) (Nat.cast_nonneg d) le_rfl
  have h₂ := PowerCap.of_le h.base (by norm_num) h.base
  exact (h₂.left h).add (PowerCap.unit h.base zero_le_one)

theorem TrialReference.row (h : TrialReference d 401 S P W (basisDiag b m))
    (hm : PowerCap d 401 1 ‖basisDiag b m‖)
    (hd : 100 ≤ (d:ℝ)) (i : SignedSlot d)
    (ho : TraceSymbol d 15 S P (gridOutput b y (signedSteps d) i))
    (hr : ∀ n, TraceSymbol d 9 S P (gridRotationBlock b y (signedSteps d) i n)) :
    TrialReference d 455 S P (gridDiagonalTrial b y (signedSteps d) W i)
      (basisDiag b (outputOffset y m i)) := by
  rw [← gridDiagonalTrial_free (b:=b)]
  unfold gridDiagonalTrial gridTrial gridRotated
  apply TrialReference.sum (m:=452) (signedSlots_cap hd) (PowerCap.scale h.fit)
  intro n _
  rw [gridDiagonalTrial_column,gridDiagonalTrial_column]
  have hx := (hr n).mul ho
  refine (h.left hx.op hx.comm hm ?_).right (ho.mul (hr n)).op
  unfold gridRotationBlock gridOutput
  rw [basisDiag_mul,basisDiag_comm]

end HighDimensionalNeumannPolya
