module

public import HighDimensionalNeumannPolya.GridRotationBlocks

/-! A finite Sylvester equation in trace norm. The lower bound on
the root costs one reciprocal, independently of the grid cardinality. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

theorem gridBracket_root {x : ι → ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : c ≤ T) (hx : ∀ i, c ≤ x i) (ht : ∀ i, x i ≤ T) :
    traceNorm (gridBracket b A x) ≤ c⁻¹ * traceNorm (gridBracket b A (fun i => x i ^ 2)) := by
  let C := gridBracket b A x
  let Z := basisDiag b (fun i => T - x i)
  let X := basisDiag b x
  have hz : ‖Z‖ ≤ T-c := basisDiag_norm b (sub_nonneg.mpr hT)
    (fun i => by rw [abs_of_nonneg (sub_nonneg.mpr (ht i))]; exact sub_le_sub_left (hx i) _)
  have he : Z = (T:ℂ) • (1 : H →L[ℂ] H) - X := by
    apply basis_ext b
    intro i
    simp [Z,X,sub_smul]
  have hxx : basisDiag b (fun i => x i^2) = X*X := by simp only [X,basisDiag_mul,sq]
  have hf : (T:ℂ) • C + (T:ℂ) • C =
      gridBracket b A (fun i => x i^2) + Z*C + C*Z := by
    rw [he,gridBracket,hxx,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    change (T:ℂ) • (X*A-A*X) + (T:ℂ) • (X*A-A*X) = _
    dsimp only [C,gridBracket,X]
    noncomm_ring
  rw [← add_smul] at hf
  have hn := congrArg traceNorm hf
  rw [traceNorm_smul (isTraceClass_of_finiteDimensional_domain _),← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ T+T by linarith)] at hn
  have hu := (le_of_eq hn).trans ((finiteTrace_add _ _).trans
    (add_le_add ((finiteTrace_add _ _).trans (add_le_add le_rfl (finiteTrace_left C Z)))
      (finiteTrace_right C Z)))
  rw [inv_mul_eq_div,le_div_iff₀ hc]
  change traceNorm C * c ≤ _
  linarith only [hu,mul_le_mul_of_nonneg_right hz (traceNorm_nonneg C),
    mul_nonneg hc.le (traceNorm_nonneg C)]

end HighDimensionalNeumannPolya
