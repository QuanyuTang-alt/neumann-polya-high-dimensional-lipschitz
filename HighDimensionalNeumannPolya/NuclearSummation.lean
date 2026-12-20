module

public import HighDimensionalNeumannPolya.NuclearCountable

/-!
Countably many nuclear expansions with summable costs form a single
absolutely convergent rank-one expansion. The resulting operator is
their operator-norm sum. Near-minimal expansions are obtained from the
defining infimum, without assuming that the infimum is attained.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem IsTraceClass.exists_series_cost_lt {A : H →L[ℂ] K} (hA : IsTraceClass A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : NuclearSeries ℕ H K, s.operator = A ∧ s.cost < (nuclearNorm A).toReal + ε := by
  have hn := hA.nuclearNorm_lt_top.ne
  have hlt : nuclearNorm A < ENNReal.ofReal ((nuclearNorm A).toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hn]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
  obtain ⟨s, hs⟩ := iInf_lt_iff.mp hlt
  refine ⟨s.val, s.property, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs

namespace NuclearSeries

def flatten (s : ι → NuclearSeries κ H K) (hs : Summable (fun i => (s i).cost)) :
    NuclearSeries (ι × κ) H K where
  target p := (s p.1).target p.2
  source p := (s p.1).source p.2
  summable_cost := (summable_prod_of_nonneg
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      ⟨fun i => (s i).summable_cost, hs⟩

theorem flatten_cost (s : ι → NuclearSeries κ H K) (hs : Summable (fun i => (s i).cost)) :
    (flatten s hs).cost = ∑' i, (s i).cost :=
  (flatten s hs).summable_cost.tsum_prod' (fun i => (s i).summable_cost)

variable [CompleteSpace K]

theorem summable_operator_of_cost (s : ι → NuclearSeries κ H K)
    (hs : Summable (fun i => (s i).cost)) : Summable (fun i => (s i).operator) :=
  hs.of_norm_bounded (fun i => (s i).norm_operator_le_cost)

theorem flatten_operator (s : ι → NuclearSeries κ H K)
    (hs : Summable (fun i => (s i).cost)) :
    (flatten s hs).operator = ∑' i, (s i).operator :=
  (flatten s hs).summable_operators.tsum_prod' (fun i => (s i).summable_operators)

theorem nuclearNorm_tsum_operator_le [Countable ι] [Countable κ]
    (s : ι → NuclearSeries κ H K) (hs : Summable (fun i => (s i).cost)) :
    nuclearNorm (∑' i, (s i).operator) ≤ ENNReal.ofReal (∑' i, (s i).cost) := by
  rw [← flatten_operator s hs, ← flatten_cost s hs]
  exact (flatten s hs).nuclearNorm_operator_le_cost

end NuclearSeries

end HighDimensionalNeumannPolya
