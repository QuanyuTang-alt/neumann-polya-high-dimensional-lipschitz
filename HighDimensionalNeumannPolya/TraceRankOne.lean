module

public import HighDimensionalNeumannPolya.TraceIntegration

/-!
Rank-one kernels as elements of the nuclear Banach space, with their
exact norms and traces. Convergence of both Hilbert-space vectors gives
convergence of the kernel in nuclear norm.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace
open Filter MeasureTheory

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H K α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def rankOne (x : K) (y : H) : TraceOperator H K :=
  ofExpansion (rankOneSeries x y)

omit [CompleteSpace H] [CompleteSpace K] in
@[simp] theorem rankOne_operator (x : K) (y : H) :
    (rankOne x y).operator = InnerProductSpace.rankOne ℂ x y :=
  rankOneSeries_operator x y

omit [CompleteSpace H] [CompleteSpace K] in
theorem norm_rankOne (x : K) (y : H) : ‖rankOne x y‖ = ‖x‖ * ‖y‖ := by
  rw [norm_def, rankOne_operator, traceNorm, nuclearNorm_rankOne,
    ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem trace_rankOne (x y : H) : trace (rankOne x y) = ⟪y, x⟫_ℂ := by
  rw [trace_apply]
  change operatorTrace (rankOneSeries x y).operator = _
  rw [NuclearSeries.operatorTrace_eq_trace]
  simp only [NuclearSeries.trace, rankOneSeries, tsum_fintype, Fintype.sum_unique]

omit [CompleteSpace H] in
theorem rankOne_sub_rankOne (x x' : K) (y y' : H) :
    rankOne x y - rankOne x' y' = rankOne (x - x') y + rankOne x' (y - y') := by
  apply ext
  simp only [operator_sub, operator_add, rankOne_operator, map_sub, sub_apply]
  abel

omit [CompleteSpace H] in
theorem norm_rankOne_sub_le (x x' : K) (y y' : H) :
    ‖rankOne x y - rankOne x' y'‖ ≤ ‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖ := by
  rw [rankOne_sub_rankOne]
  simpa only [norm_rankOne] using norm_add_le (rankOne (x - x') y) (rankOne x' (y - y'))

omit [CompleteSpace H] in
theorem tendsto_rankOne {l : Filter α} {x : α → K} {y : α → H} {x₀ : K} {y₀ : H}
    (hx : Tendsto x l (nhds x₀)) (hy : Tendsto y l (nhds y₀)) :
    Tendsto (fun i => rankOne (x i) (y i)) l (nhds (rankOne x₀ y₀)) := by
  have hu : Tendsto (fun i => ‖x i - x₀‖ * ‖y i‖ + ‖x₀‖ * ‖y i - y₀‖) l (nhds 0) := by
    have hx' := tendsto_iff_norm_sub_tendsto_zero.mp hx
    have hy' := tendsto_iff_norm_sub_tendsto_zero.mp hy
    simpa only [zero_mul, mul_zero, add_zero] using (hx'.mul hy.norm).add (hy'.const_mul ‖x₀‖)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => norm_nonneg _) (fun i => norm_rankOne_sub_le (x i) x₀ (y i) y₀))

omit [CompleteSpace H] in
theorem continuous_rankOne : Continuous (fun p : K × H => rankOne p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact tendsto_rankOne continuous_fst.continuousAt continuous_snd.continuousAt

variable [MeasurableSpace α] {μ : Measure α}

omit [CompleteSpace H] in
theorem integrable_rankOne {x : α → K} {y : α → H}
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ)
    (hxy : Integrable (fun i => ‖x i‖ * ‖y i‖) μ) :
    Integrable (fun i => rankOne (x i) (y i)) μ := by
  have hpair : AEStronglyMeasurable (fun i => (x i, y i)) μ := hx.prodMk hy
  have hm := Continuous.comp_aestronglyMeasurable
    (g := fun p : K × H => rankOne p.1 p.2) (f := fun i => (x i, y i))
    (μ := μ) (continuous_rankOne (H := H) (K := K)) hpair
  exact hxy.mono' hm (Eventually.of_forall (fun i => (norm_rankOne (x i) (y i)).le))

omit [CompleteSpace H] in
theorem isTraceClass_integral_rankOne {x : α → K} {y : α → H}
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ)
    (hxy : Integrable (fun i => ‖x i‖ * ‖y i‖) μ) :
    IsTraceClass (∫ i, InnerProductSpace.rankOne ℂ (x i) (y i) ∂μ) := by
  simpa only [rankOne_operator] using isTraceClass_integral (integrable_rankOne hx hy hxy)

omit [CompleteSpace H] in
theorem traceNorm_integral_rankOne_le {x : α → K} {y : α → H}
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ)
    (hxy : Integrable (fun i => ‖x i‖ * ‖y i‖) μ) :
    traceNorm (∫ i, InnerProductSpace.rankOne ℂ (x i) (y i) ∂μ) ≤
      ∫ i, ‖x i‖ * ‖y i‖ ∂μ := by
  have h := traceNorm_integral_le (integrable_rankOne hx hy hxy)
  change traceNorm (∫ i, (rankOne (x i) (y i)).operator ∂μ) ≤
    ∫ i, ‖rankOne (x i) (y i)‖ ∂μ at h
  simpa only [rankOne_operator, norm_rankOne] using h

end HighDimensionalNeumannPolya.TraceOperator
