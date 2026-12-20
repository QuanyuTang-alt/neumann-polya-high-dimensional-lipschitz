module

public import HighDimensionalNeumannPolya.TraceSpace
public import Mathlib.Analysis.Normed.Group.Completeness

/-!
Completeness of the nuclear trace ideal. Absolutely summable series of
trace-class operators are expanded with summably small excess cost.
Flattening those expansions constructs their limit, and the expansion
tails prove convergence in nuclear norm.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators
open Filter

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def ofExpansion [Countable ι] (s : NuclearSeries ι H K) : TraceOperator H K :=
  ⟨s.operator, s.isTraceClass_operator⟩

omit [CompleteSpace H] [CompleteSpace K] in
@[simp] theorem ofExpansion_operator [Countable ι] (s : NuclearSeries ι H K) :
    (ofExpansion s).operator = s.operator := rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem ofExpansion_norm_le [Countable ι] (s : NuclearSeries ι H K) :
    ‖ofExpansion s‖ ≤ s.cost := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top s.nuclearNorm_operator_le_cost
  simpa only [norm_def, traceNorm, ofExpansion_operator,
    ENNReal.toReal_ofReal s.cost_nonneg] using h

omit [CompleteSpace H] in
theorem operator_sum (s : Finset ι) (A : ι → TraceOperator H K) :
    (∑ i ∈ s, A i).operator = ∑ i ∈ s, (A i).operator := by
  change inclusion (∑ i ∈ s, A i) = ∑ i ∈ s, inclusion (A i)
  exact map_sum inclusion A s

def sumExpansions (s : ℕ → NuclearSeries ℕ H K)
    (hs : Summable (fun i => (s i).cost)) : TraceOperator H K :=
  ofExpansion (NuclearSeries.flatten s hs)

omit [CompleteSpace H] in
theorem sumExpansions_operator (s : ℕ → NuclearSeries ℕ H K)
    (hs : Summable (fun i => (s i).cost)) :
    (sumExpansions s hs).operator = ∑' i, (s i).operator :=
  NuclearSeries.flatten_operator s hs

omit [CompleteSpace H] [CompleteSpace K] in
theorem sumExpansions_norm_le (s : ℕ → NuclearSeries ℕ H K)
    (hs : Summable (fun i => (s i).cost)) :
    ‖sumExpansions s hs‖ ≤ ∑' i, (s i).cost := by
  change ‖ofExpansion (NuclearSeries.flatten s hs)‖ ≤ _
  rw [← NuclearSeries.flatten_cost s hs]
  exact ofExpansion_norm_le _

omit [CompleteSpace H] in
theorem sumExpansions_sub_partial (s : ℕ → NuclearSeries ℕ H K)
    (hs : Summable (fun i => (s i).cost)) (n : ℕ) :
    sumExpansions s hs - ∑ i ∈ Finset.range n, ofExpansion (s i) =
      sumExpansions (fun i => s (i + n)) ((summable_nat_add_iff n).mpr hs) := by
  apply ext
  rw [operator_sub, operator_sum, sumExpansions_operator, sumExpansions_operator]
  simp only [ofExpansion_operator]
  exact (eq_sub_of_add_eq'
    ((NuclearSeries.summable_operator_of_cost s hs).sum_add_tsum_nat_add n)).symm

omit [CompleteSpace H] in
theorem sumExpansions_sub_partial_norm_le (s : ℕ → NuclearSeries ℕ H K)
    (hs : Summable (fun i => (s i).cost)) (n : ℕ) :
    ‖sumExpansions s hs - ∑ i ∈ Finset.range n, ofExpansion (s i)‖ ≤
      ∑' i, (s (i + n)).cost := by
  rw [sumExpansions_sub_partial]
  exact sumExpansions_norm_le _ _

omit [CompleteSpace H] in
theorem tendsto_sumExpansions (s : ℕ → NuclearSeries ℕ H K)
    (hs : Summable (fun i => (s i).cost)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ofExpansion (s i))
      atTop (nhds (sumExpansions s hs)) := by
  have ht : Tendsto (fun n => ∑' i, (s (i + n)).cost) atTop (nhds 0) := by
    have he (n : ℕ) : (∑' i, (s (i + n)).cost) =
        (∑' i, (s i).cost) - ∑ i ∈ Finset.range n, (s i).cost :=
      eq_sub_of_add_eq' (hs.sum_add_tsum_nat_add n)
    simp_rw [he]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, (s i).cost)).sub
      (hs.hasSum_iff_tendsto_nat.mp hs.hasSum)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [norm_sub_rev _ (sumExpansions s hs)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (sumExpansions_sub_partial_norm_le s hs)

instance : CompleteSpace (TraceOperator H K) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  have hex (i : ℕ) := (u i).traceClass.exists_series_cost_lt
    (ε := (1 / (2 : ℝ)) ^ i) (by positivity)
  choose s hsrep hscost using hex
  have hs : Summable (fun i => (s i).cost) :=
    Summable.of_nonneg_of_le (fun i => (s i).cost_nonneg)
      (fun i => (hscost i).le) (hu.add summable_geometric_two)
  have he (i : ℕ) : ofExpansion (s i) = u i := ext (hsrep i)
  refine ⟨sumExpansions s hs, ?_⟩
  simpa only [he] using tendsto_sumExpansions s hs

omit [CompleteSpace H] in
theorem operator_tsum {A : ι → TraceOperator H K} (hA : Summable A) :
    (∑' i, A i).operator = ∑' i, (A i).operator :=
  inclusion.map_tsum hA

theorem trace_tsum {A : ι → TraceOperator H H} (hA : Summable A) :
    operatorTrace (∑' i, A i).operator = ∑' i, operatorTrace (A i).operator :=
  trace.map_tsum hA

end HighDimensionalNeumannPolya.TraceOperator
