module

public import HighDimensionalNeumannPolya.TraceClass

/-!
Zero extension of nuclear expansions along injections. In particular
every countable expansion has an expansion indexed by the natural
numbers, with the same operator, trace and cost.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.NuclearSeries

variable {H K ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem extend_norm_product (s : NuclearSeries ι H K) (e : ι → κ)
    (he : Function.Injective e) (j : κ) :
    ‖Function.extend e s.target 0 j‖ * ‖Function.extend e s.source 0 j‖ =
      Function.extend e (fun i => ‖s.target i‖ * ‖s.source i‖) 0 j := by
  classical
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [he.extend_apply]
  · simp only [Function.extend_apply' _ _ _ hj, Pi.zero_apply, norm_zero, mul_zero]

theorem extend_rankOne (s : NuclearSeries ι H K) (e : ι → κ)
    (he : Function.Injective e) (j : κ) :
    InnerProductSpace.rankOne ℂ (Function.extend e s.target 0 j)
        (Function.extend e s.source 0 j) =
      Function.extend e (fun i => InnerProductSpace.rankOne ℂ (s.target i) (s.source i)) 0 j := by
  classical
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [he.extend_apply]
  · simp only [Function.extend_apply' _ _ _ hj, Pi.zero_apply, map_zero]

def extend (s : NuclearSeries ι H K) (e : ι → κ) (he : Function.Injective e) :
    NuclearSeries κ H K where
  target := Function.extend e s.target 0
  source := Function.extend e s.source 0
  summable_cost := by
    simp_rw [s.extend_norm_product e he]
    exact (summable_extend_zero he).mpr s.summable_cost

theorem extend_cost (s : NuclearSeries ι H K) (e : ι → κ) (he : Function.Injective e) :
    (s.extend e he).cost = s.cost := by
  simp only [cost, extend]
  simp_rw [s.extend_norm_product e he]
  exact tsum_extend_zero he _

theorem extend_operator (s : NuclearSeries ι H K) (e : ι → κ) (he : Function.Injective e) :
    (s.extend e he).operator = s.operator := by
  simp only [operator, extend]
  simp_rw [s.extend_rankOne e he]
  exact tsum_extend_zero he _

def toNat [Countable ι] (s : NuclearSeries ι H K) : NuclearSeries ℕ H K := by
  letI := Encodable.ofCountable ι
  exact s.extend Encodable.encode Encodable.encode_injective

theorem toNat_cost [Countable ι] (s : NuclearSeries ι H K) : s.toNat.cost = s.cost := by
  exact s.extend_cost _ _

theorem toNat_operator [Countable ι] (s : NuclearSeries ι H K) :
    s.toNat.operator = s.operator := by exact s.extend_operator _ _

theorem isTraceClass_operator [Countable ι] (s : NuclearSeries ι H K) :
    IsTraceClass s.operator := ⟨s.toNat, s.toNat_operator⟩

theorem nuclearNorm_operator_le_cost [Countable ι] (s : NuclearSeries ι H K) :
    nuclearNorm s.operator ≤ ENNReal.ofReal s.cost := by
  simpa only [toNat_cost] using nuclearNorm_le_cost s.toNat s.toNat_operator

variable [CompleteSpace H]

theorem toNat_trace [Countable ι] (s : NuclearSeries ι H H) : s.toNat.trace = s.trace :=
  trace_representation_independent _ _ s.toNat_operator

theorem operatorTrace_eq_trace [Countable ι] (s : NuclearSeries ι H H) :
    operatorTrace s.operator = s.trace := by
  rw [operatorTrace_eq_series _ s.toNat_operator, s.toNat_trace]

end HighDimensionalNeumannPolya.NuclearSeries
