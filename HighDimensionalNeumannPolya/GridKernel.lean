module

public import HighDimensionalNeumannPolya.GridEntry
public import HighDimensionalNeumannPolya.FiniteMatrixNuclearEmbedding
public import HighDimensionalNeumannPolya.TraceIntegration

/-! Finite kernels in an orthonormal basis, their entry integrals
and the trace norm of the integral. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {ι H P : Type} [Fintype ι] [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis ι ℂ H)

def gridKernel (f : ι → ι → ℂ) :=
  ∑ i, ∑ j, f i j • InnerProductSpace.rankOne ℂ (b i) (b j)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridKernel_entry (f : ι → ι → ℂ) (i j : ι) : gridEntry b (gridKernel b f) i j = f i j := by
  classical
  simp only [gridKernel,gridEntry,sum_apply,smul_apply,InnerProductSpace.rankOne_apply,
    inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
  simp

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridKernel_continuous {P : Type} [TopologicalSpace P] {f : P → ι → ι → ℂ}
    (hf : ∀ i j, Continuous (fun x => f x i j)) : Continuous (fun x => gridKernel b (f x)) := by
  unfold gridKernel
  fun_prop

omit [FiniteDimensional ℂ H] in
theorem gridEntry_integral {A : P → H →L[ℂ] H} (ha : Integrable A μ) (i j : ι) :
    gridEntry b (∫ x, A x ∂μ) i j = ∫ x, gridEntry b (A x) i j ∂μ := by
  let L := (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b j))
  exact (L.integral_comp_comm ha).symm

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridKernel_integrable {f : P → ι → ι → ℂ}
    (hf : ∀ i j, Integrable (fun x => f x i j) μ) : Integrable (fun x => gridKernel b (f x)) μ := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hf i j).smul_const _

omit [FiniteDimensional ℂ H] in
theorem gridKernel_integral {f : P → ι → ι → ℂ}
    (hf : ∀ i j, Integrable (fun x => f x i j) μ) :
    (∫ x, gridKernel b (f x) ∂μ) = gridKernel b (fun i j => ∫ x, f x i j ∂μ) := by
  apply gridEntry_ext b
  intro i j
  rw [gridEntry_integral b (gridKernel_integrable b hf)]
  simp only [gridKernel_entry]

theorem finiteTrace_integral {A : P → H →L[ℂ] H} (ha : Integrable A μ) :
    traceNorm (∫ x, A x ∂μ) ≤ ∫ x, traceNorm (A x) ∂μ :=
  TraceOperator.traceNorm_integral_le (finiteMatrixTraceOperatorContinuous.integrable_comp ha)

theorem finiteTrace_integrable {A : P → H →L[ℂ] H} (ha : Integrable A μ) :
    Integrable (fun x => traceNorm (A x)) μ :=
  (finiteMatrixTraceOperatorContinuous.integrable_comp ha).norm

theorem finiteTrace_integral_le {A : P → H →L[ℂ] H} (ha : Integrable A μ) {f : P → ℝ}
    (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, traceNorm (A x) ≤ f x) :
    traceNorm (∫ x, A x ∂μ) ≤ ∫ x, f x ∂μ :=
  (finiteTrace_integral ha).trans (integral_mono_ae (finiteTrace_integrable ha) hf h)

end HighDimensionalNeumannPolya
