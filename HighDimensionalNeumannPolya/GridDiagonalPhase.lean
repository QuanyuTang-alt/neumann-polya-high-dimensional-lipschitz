module

public import HighDimensionalNeumannPolya.GridEntry
public import HighDimensionalNeumannPolya.FiniteTraceInequalities
public import HighDimensionalNeumannPolya.ScalarFourierInversion

/-! Multiplication of entries by a separated Fourier phase is
contractive for both the operator and the trace norm. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : OrthonormalBasis ι ℂ H)

theorem gridPhase_inner (m : ι → ℂ) (i : ι) (v : H) :
    ⟪b i, finiteBasisDiagonal b m v⟫_ℂ = m i * ⟪b i,v⟫_ℂ := by
  classical
  simp only [finiteBasisDiagonal,sum_apply,smul_apply,inner_sum,inner_smul_right,
    InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single i]
  · simp only [b.inner_eq_one,mul_one]
  · intro j _ hj
    rw [b.inner_eq_zero (Ne.symm hj),mul_zero,mul_zero]
  · simp

theorem gridPhase_norm {m : ι → ℂ} (hm : ∀ i, ‖m i‖ = 1) :
    ‖finiteBasisDiagonal b m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← b.sum_sq_norm_inner_right,← b.sum_sq_norm_inner_right x]
  simp only [gridPhase_inner,norm_mul,hm,one_mul,le_refl]

def phaseAction (x y : ι → ℝ) (A : H →L[ℂ] H) (u : ℝ) :=
  finiteBasisDiagonal b (fun i => scalarWave u (x i)) *
    A * finiteBasisDiagonal b (fun j => scalarWave u (y j))

variable (x y : ι → ℝ) (A : H →L[ℂ] H)

theorem phaseAction_continuous : Continuous (phaseAction b x y A) := by
  unfold phaseAction finiteBasisDiagonal scalarWave
  fun_prop

theorem phaseAction_entry (u : ℝ) (i j : ι) :
    gridEntry b (phaseAction b x y A u) i j =
      scalarWave u ((x i + y j : ℝ) : ℂ) * gridEntry b A i j := by
  simp only [gridEntry,phaseAction,mul_apply_eq_comp,finiteBasisDiagonal_apply_basis,
    map_smul,inner_smul_right,gridPhase_inner,scalarWave,Complex.ofReal_add,
    mul_add,Complex.exp_add]
  ring

theorem phaseAction_norm (u : ℝ) : ‖phaseAction b x y A u‖ ≤ ‖A‖ := by
  unfold phaseAction
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (gridPhase_norm b
    (fun i => scalarWave_norm_of_im_zero (Complex.ofReal_im _) u))).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (gridPhase_norm b (fun i => scalarWave_norm_of_im_zero (Complex.ofReal_im _) u)))

theorem phaseAction_trace [CompleteSpace H] [FiniteDimensional ℂ H] (u : ℝ) :
    traceNorm (phaseAction b x y A u) ≤ traceNorm A := by
  rw [phaseAction,mul_assoc]
  exact finiteTrace_contract A
    (gridPhase_norm b (fun i => scalarWave_norm_of_im_zero (Complex.ofReal_im _) u))
    (gridPhase_norm b (fun i => scalarWave_norm_of_im_zero (Complex.ofReal_im _) u))

end HighDimensionalNeumannPolya
