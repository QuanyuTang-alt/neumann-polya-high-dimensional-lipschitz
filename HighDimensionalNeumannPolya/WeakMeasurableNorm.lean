module

public import HighDimensionalNeumannPolya.WeakOperatorProducts
public import HighDimensionalNeumannPolya.TraceApproximation
public import HighDimensionalNeumannPolya.UpperCountShift

/-! Norm-measurability by countable tests. Nuclear operators form
a separable subset in the operator metric, even when the space of
all bounded operators is nonseparable. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
  {P : Type*} [MeasurableSpace P]

theorem WeaklyMeasurableOperators.norm {A : P → H →L[ℂ] H} (h : WeaklyMeasurableOperators A) :
    Measurable (fun p => ‖A p‖) := by
  let u := denseSeq H
  apply measurable_of_Iic
  intro M
  by_cases hM : 0 ≤ M
  · have he : (fun p => ‖A p‖) ⁻¹' Iic M = ⋂ i, ⋂ j,
        {p | ‖⟪u i,A p (u j)⟫_ℂ‖ ≤ ‖u i‖ * (M * ‖u j‖)} := by
      ext p
      simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_iInter,Set.mem_ofPred_eq]
      constructor
      · exact fun h' i j => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((A p).le_of_opNorm_le h' _) (norm_nonneg _))
      intro h'
      have hb (x y : H) : ‖⟪x,A p y⟫_ℂ‖ ≤ ‖x‖ * (M * ‖y‖) :=
        (denseRange_denseSeq H).induction_on₂
          (p:=fun x y => ‖⟪x,A p y⟫_ℂ‖ ≤ ‖x‖ * (M * ‖y‖))
          (isClosed_le (by fun_prop) (by fun_prop)) h' x y
      apply ContinuousLinearMap.opNorm_le_bound _ hM
      intro y
      by_cases hy : A p y = 0
      · rw [hy,norm_zero]; positivity
      have hb' := hb (A p y) y
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at hb'
      exact le_of_mul_le_mul_left hb' (norm_pos_iff.mpr hy)
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le (h _ _).norm measurable_const
  have he : (fun p => ‖A p‖) ⁻¹' Iic M = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
    hM ((norm_nonneg (A p)).trans hp)
  rw [he]
  exact MeasurableSet.empty

variable [CompleteSpace H]

theorem traceClass_separable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeparableSpace H] [CompleteSpace H] :
    IsSeparable {T : H →L[ℂ] H | IsTraceClass T} := by
  let F (n : ℕ) (z : ℕ → H × H) := ∑ i ∈ Finset.range n,
    InnerProductSpace.rankOne ℂ (z i).1 (z i).2
  have hc (n) : Continuous (F n) := by
    unfold F
    apply continuous_finsetSum
    intro i _
    have he : Continuous (fun z : ℕ → H × H => z i) := continuous_apply i
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp he.snd)).clm_apply
      he.fst
  have hs : IsSeparable (closure (⋃ n, Set.range (F n))) :=
    isSeparable_closure.mpr (IsSeparable.iUnion fun n => isSeparable_range (hc n))
  apply hs.mono
  rintro T ⟨s,rfl⟩
  have ht : Tendsto (fun n => F n (fun i => (s.target i,s.source i))) atTop (𝓝 s.operator) :=
    s.summable_operators.hasSum.tendsto_sum_nat
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_iUnion.mpr ⟨n,_,rfl⟩)

end HighDimensionalNeumannPolya
