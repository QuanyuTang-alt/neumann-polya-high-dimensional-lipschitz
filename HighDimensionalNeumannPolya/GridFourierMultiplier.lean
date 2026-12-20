module

public import HighDimensionalNeumannPolya.GridKernel
public import HighDimensionalNeumannPolya.GridDiagonalPhase

/-! Fourier multipliers of a sum of two diagonal coordinates on the trace class. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis ι ℂ H) (x y : ι → ℝ) (A : H →L[ℂ] H)
  (g : SchwartzMap ℝ ℂ)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem phaseAction_integrable :
    Integrable (fun u => angularFourierWeight g u • phaseAction b x y A u) := by
  refine ((angularFourierWeight_integrable g).norm.mul_const ‖A‖).mono'
    ((angularFourierWeight_continuous g).smul
      (phaseAction_continuous b x y A)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (phaseAction_norm b x y A u) (norm_nonneg _)

omit [FiniteDimensional ℂ H] in
theorem phaseAction_integral :
    (∫ u, angularFourierWeight g u • phaseAction b x y A u) =
    gridKernel b (fun i j => g (x i + y j) * gridEntry b A i j) := by
  apply gridEntry_ext b
  intro i j
  rw [gridEntry_integral b (phaseAction_integrable b x y A g),gridKernel_entry,
    ← angularFourierWeight_inversion,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  change ⟪b i, (angularFourierWeight g u • phaseAction b x y A u) (b j)⟫_ℂ = _
  rw [smul_apply,inner_smul_right]
  change angularFourierWeight g u * gridEntry b (phaseAction b x y A u) i j = _
  rw [phaseAction_entry,mul_assoc]

theorem gridFourierMultiplier :
    traceNorm (gridKernel b (fun i j => g (x i + y j) * gridEntry b A i j)) ≤
    (∫ u, ‖angularFourierWeight g u‖) * traceNorm A := by
  rw [← phaseAction_integral,← integral_mul_const]
  apply finiteTrace_integral_le (phaseAction_integrable b x y A g)
    ((angularFourierWeight_integrable g).norm.mul_const _)
  filter_upwards with u
  rw [traceNorm_smul (isTraceClass_of_finiteDimensional_domain _)]
  exact mul_le_mul_of_nonneg_left (phaseAction_trace b x y A u) (norm_nonneg _)

end HighDimensionalNeumannPolya
