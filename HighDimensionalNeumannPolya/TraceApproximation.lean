module

public import HighDimensionalNeumannPolya.HilbertSchmidtNuclear

/-!
Finite-rank approximation of nuclear operators in the genuine nuclear
norm. The approximants are the finite partial sums of a rank-one
expansion, and the error is bounded by its absolutely convergent tail.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def rankOneSeries (x : K) (y : H) : NuclearSeries Unit H K where
  target _ := x
  source _ := y
  summable_cost := Summable.of_finite

omit [CompleteSpace H] [CompleteSpace K] in
theorem rankOneSeries_operator (x : K) (y : H) :
    (rankOneSeries x y).operator = InnerProductSpace.rankOne ℂ x y := by
  simp [NuclearSeries.operator, rankOneSeries]

omit [CompleteSpace H] [CompleteSpace K] in
theorem rankOneSeries_cost (x : K) (y : H) :
    (rankOneSeries x y).cost = ‖x‖ * ‖y‖ := by simp [NuclearSeries.cost, rankOneSeries]

omit [CompleteSpace H] [CompleteSpace K] in
theorem isTraceClass_rankOne (x : K) (y : H) :
    IsTraceClass (InnerProductSpace.rankOne ℂ x y) := by
  rw [← rankOneSeries_operator x y]
  exact (rankOneSeries x y).isTraceClass_operator

omit [CompleteSpace H] [CompleteSpace K] in
theorem nuclearNorm_rankOne (x : K) (y : H) :
    nuclearNorm (InnerProductSpace.rankOne ℂ x y) = ENNReal.ofReal (‖x‖ * ‖y‖) := by
  apply le_antisymm
  · have h := (rankOneSeries x y).nuclearNorm_operator_le_cost
    rwa [rankOneSeries_operator, rankOneSeries_cost] at h
  · simpa only [InnerProductSpace.norm_rankOne] using
      ofReal_norm_le_nuclearNorm (InnerProductSpace.rankOne ℂ x y)

omit [CompleteSpace H] in
theorem IsTraceClass.finset_sum (s : Finset ι) (A : ι → H →L[ℂ] K)
    (hA : ∀ i ∈ s, IsTraceClass (A i)) : IsTraceClass (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTraceClass_zero (H := H) (K := K)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

namespace NuclearSeries

def partialOperator (s : NuclearSeries ℕ H K) (n : ℕ) : H →L[ℂ] K :=
  ∑ i ∈ Finset.range n, InnerProductSpace.rankOne ℂ (s.target i) (s.source i)

omit [CompleteSpace H] in
theorem partialOperator_isTraceClass (s : NuclearSeries ℕ H K) (n : ℕ) :
    IsTraceClass (s.partialOperator n) :=
  IsTraceClass.finset_sum _ _ (fun i _ => isTraceClass_rankOne (s.target i) (s.source i))

omit [CompleteSpace H] [CompleteSpace K] in
theorem partialOperator_finiteDimensional_range (s : NuclearSeries ℕ H K) (n : ℕ) :
    FiniteDimensional ℂ (s.partialOperator n).range := by
  classical
  let T : Submodule ℂ K := Submodule.span ℂ (s.target '' (Finset.range n : Set ℕ))
  let : FiniteDimensional ℂ T :=
    FiniteDimensional.span_of_finite ℂ ((Finset.range n).finite_toSet.image s.target)
  apply Submodule.finiteDimensional_of_le (S₂ := T)
  rintro _ ⟨x, rfl⟩
  change s.partialOperator n x ∈ T
  simp only [partialOperator, sum_apply]
  apply Submodule.sum_mem
  intro i hi
  exact T.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)

omit [CompleteSpace H] in
theorem nuclearNorm_sub_partialOperator_le (s : NuclearSeries ℕ H K) (n : ℕ) :
    nuclearNorm (s.operator - s.partialOperator n) ≤ ENNReal.ofReal (s.tail n).cost :=
  nuclearNorm_le_cost _ (s.tail_operator n)

omit [CompleteSpace H] in
theorem tendsto_nuclearNorm_sub_partialOperator (s : NuclearSeries ℕ H K) :
    Filter.Tendsto (fun n => nuclearNorm (s.operator - s.partialOperator n))
      Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n => ENNReal.ofReal (s.tail n).cost)
      Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp s.tendsto_tail_cost
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (s.nuclearNorm_sub_partialOperator_le)

omit [CompleteSpace H] in
theorem tendsto_partialOperator (s : NuclearSeries ℕ H K) :
    Filter.Tendsto s.partialOperator Filter.atTop (nhds s.operator) :=
  s.summable_operators.hasSum_iff_tendsto_nat.mp s.summable_operators.hasSum

end NuclearSeries

omit [CompleteSpace H] in
theorem IsTraceClass.exists_finiteRank_approximation {A : H →L[ℂ] K} (hA : IsTraceClass A) :
    ∃ F : ℕ → H →L[ℂ] K,
      (∀ n, IsTraceClass (F n) ∧ FiniteDimensional ℂ (F n).range) ∧
      Filter.Tendsto (fun n => nuclearNorm (A - F n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto F Filter.atTop (nhds A) := by
  refine ⟨hA.choose.partialOperator, fun n =>
    ⟨hA.choose.partialOperator_isTraceClass n, hA.choose.partialOperator_finiteDimensional_range n⟩,
    ?_, ?_⟩
  · simpa only [hA.choose_spec] using hA.choose.tendsto_nuclearNorm_sub_partialOperator
  · simpa only [hA.choose_spec] using hA.choose.tendsto_partialOperator

end HighDimensionalNeumannPolya
