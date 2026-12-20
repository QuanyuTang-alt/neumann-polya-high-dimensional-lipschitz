module

public import HighDimensionalNeumannPolya.GridDividedDifference
public import HighDimensionalNeumannPolya.GridFourierMultiplier
public import HighDimensionalNeumannPolya.PrimaryRotationFourier

/-! The derivative Fourier bound for diagonal commutators. -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) (x : ι → ℝ)

theorem gridBracket_fourier {ψ : ℝ → ℝ} {g : SchwartzMap ℝ ℂ}
    (hg : ∀ t, HasDerivAt (fun s => (ψ s : ℂ)) (g t) t) :
    traceNorm (gridBracket b A (ψ ∘ x)) ≤
    (∫ u, ‖angularFourierWeight g u‖) * traceNorm (gridBracket b A x) := by
  let f : ℝ → ι → ι → ℂ := fun θ i j =>
    g (θ*x i+(1-θ)*x j) * gridEntry b (gridBracket b A x) i j
  have hf (i j : ι) : IntegrableOn (fun θ => f θ i j) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc
    exact (g.continuous.comp (by fun_prop :
      Continuous (fun θ => θ*x i+(1-θ)*x j))).mul continuous_const
  have he : (∫ θ in Ioc 0 1, gridKernel b (f θ)) = gridBracket b A (ψ ∘ x) := by
    rw [gridKernel_integral b (f:=f) hf]
    apply gridEntry_ext b
    intro i j
    rw [gridKernel_entry,gridEntry_bracket]
    simp only [f,gridEntry_bracket,Function.comp_apply]
    exact grid_divided_difference hg _ _ _
  rw [← he]
  refine (finiteTrace_integral_le (gridKernel_integrable b (f:=f) hf)
    (integrable_const ((∫ u, ‖angularFourierWeight g u‖) * traceNorm (gridBracket b A x)))
    ?_).trans_eq ?_
  · exact Filter.Eventually.of_forall fun θ =>
      gridFourierMultiplier b (fun i => θ * x i) (fun j => (1-θ) * x j) _ _
  · simp [Measure.real]

theorem gridBracket_rotation (k : PrimaryRotationKind) :
    traceNorm (gridBracket b A (primaryRotationProfile k ∘ x)) ≤
      (2 * Real.pi)⁻¹ * primaryRotationFourierBound * traceNorm (gridBracket b A x) := by
  refine (gridBracket_fourier b A x (ψ:=primaryRotationProfile k)
    (g:=primaryRotationDerivativeSchwartz k) (fun t =>
      ((contDiff_infty_iff_deriv.mp (primaryRotationComplexProfile_contDiff k)).1 t).hasDerivAt)).trans ?_
  rw [angularFourierWeight_norm_integral]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (primaryRotationDerivativeFourierNorm_le k) (by positivity)) (traceNorm_nonneg _)

end HighDimensionalNeumannPolya
