module

public import HighDimensionalNeumannPolya.NuclearSeries

/-!
Concrete operations on absolutely convergent rank-one expansions.
Concatenation and reindexing will give the trace ideal's triangle law.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.NuclearSeries

variable {H K L ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

def zero : NuclearSeries ι H K where
  target _ := 0
  source _ := 0
  summable_cost := by simp

@[simp] theorem zero_cost : (zero : NuclearSeries ι H K).cost = 0 := by
  simp [cost, zero]

@[simp] theorem zero_operator : (zero : NuclearSeries ι H K).operator = 0 := by
  simp [operator, zero]

def reindex (s : NuclearSeries ι H K) (e : κ ≃ ι) : NuclearSeries κ H K where
  target i := s.target (e i)
  source i := s.source (e i)
  summable_cost := e.summable_iff.mpr s.summable_cost

theorem reindex_cost (s : NuclearSeries ι H K) (e : κ ≃ ι) :
    (s.reindex e).cost = s.cost :=
  e.tsum_eq (fun i => ‖s.target i‖ * ‖s.source i‖)

theorem reindex_operator (s : NuclearSeries ι H K) (e : κ ≃ ι) :
    (s.reindex e).operator = s.operator :=
  e.tsum_eq (fun i => InnerProductSpace.rankOne ℂ (s.target i) (s.source i))

def concatenate (s : NuclearSeries ι H K) (r : NuclearSeries κ H K) :
    NuclearSeries (ι ⊕ κ) H K where
  target := Sum.elim s.target r.target
  source := Sum.elim s.source r.source
  summable_cost := Summable.sum _ s.summable_cost r.summable_cost

theorem concatenate_cost (s : NuclearSeries ι H K) (r : NuclearSeries κ H K) :
    (s.concatenate r).cost = s.cost + r.cost :=
  s.summable_cost.tsum_sum r.summable_cost

variable [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

omit [CompleteSpace H] in
theorem concatenate_operator (s : NuclearSeries ι H K) (r : NuclearSeries κ H K) :
    (s.concatenate r).operator = s.operator + r.operator :=
  s.summable_operators.tsum_sum r.summable_operators

def add (s r : NuclearSeries ℕ H K) : NuclearSeries ℕ H K :=
  (s.concatenate r).reindex Equiv.natSumNatEquivNat.symm

omit [CompleteSpace H] [CompleteSpace K] in
theorem add_cost (s r : NuclearSeries ℕ H K) :
    (s.add r).cost = s.cost + r.cost := by rw [add, reindex_cost, concatenate_cost]

omit [CompleteSpace H] in
theorem add_operator (s r : NuclearSeries ℕ H K) :
    (s.add r).operator = s.operator + r.operator := by
  rw [add, reindex_operator, concatenate_operator]

def adjoint (s : NuclearSeries ι H K) : NuclearSeries ι K H where
  target := s.source
  source := s.target
  summable_cost := by simpa only [mul_comm] using s.summable_cost

omit [CompleteSpace H] [CompleteSpace K] in
theorem adjoint_cost (s : NuclearSeries ι H K) : s.adjoint.cost = s.cost := by
  simp only [cost, adjoint, mul_comm]

theorem adjoint_operator (s : NuclearSeries ι H K) :
    s.adjoint.operator = s.operator.adjoint := by
  have h := (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap :
      (H →L[ℂ] K) →L⋆[ℂ] (K →L[ℂ] H)).map_tsum
    s.summable_operators
  change s.operator.adjoint =
    ∑' i, (InnerProductSpace.rankOne ℂ (s.target i) (s.source i)).adjoint at h
  simpa only [InnerProductSpace.adjoint_rankOne, operator, adjoint] using h.symm

def mapSource (s : NuclearSeries ι H K) (B : L →L[ℂ] H) : NuclearSeries ι L K where
  target := s.target
  source i := B.adjoint (s.source i)
  summable_cost := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i => by
      calc
        _ ≤ ‖s.target i‖ * (‖B.adjoint‖ * ‖s.source i‖) :=
          mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm _) (norm_nonneg _)
        _ = ‖B‖ * (‖s.target i‖ * ‖s.source i‖) := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          ring)
    (s.summable_cost.mul_left ‖B‖)

theorem mapSource_operator (s : NuclearSeries ι H K) (B : L →L[ℂ] H) :
    (s.mapSource B).operator = s.operator.comp B := by
  have h := ((ContinuousLinearMap.compL ℂ L H K).flip B).map_tsum s.summable_operators
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    InnerProductSpace.rankOne_comp, operator, mapSource] using h.symm

omit [CompleteSpace K] in
theorem mapSource_cost_le (s : NuclearSeries ι H K) (B : L →L[ℂ] H) :
    (s.mapSource B).cost ≤ ‖B‖ * s.cost := by
  rw [cost, cost, ← tsum_mul_left]
  apply (s.mapSource B).summable_cost.tsum_le_tsum _
    (s.summable_cost.mul_left ‖B‖)
  intro i
  change ‖s.target i‖ * ‖B.adjoint (s.source i)‖ ≤ _
  calc
    _ ≤ ‖s.target i‖ * (‖B.adjoint‖ * ‖s.source i‖) :=
      mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

def smul (s : NuclearSeries ι H K) (z : ℂ) : NuclearSeries ι H K where
  target i := z • s.target i
  source := s.source
  summable_cost := by
    simpa only [norm_smul, mul_assoc] using s.summable_cost.mul_left ‖z‖

omit [CompleteSpace H] [CompleteSpace K] in
theorem smul_cost (s : NuclearSeries ι H K) (z : ℂ) :
    (s.smul z).cost = ‖z‖ * s.cost := by
  simp only [cost, smul, norm_smul, mul_assoc, tsum_mul_left]

omit [CompleteSpace H] [CompleteSpace K] in
theorem smul_operator (s : NuclearSeries ι H K) (z : ℂ) :
    (s.smul z).operator = z • s.operator := by
  simp only [operator, smul, map_smul]
  exact tsum_const_smul'' z

omit [CompleteSpace H] in
theorem add_trace (s r : NuclearSeries ℕ H H) :
    (s.add r).trace = s.trace + r.trace := by
  calc
    _ = (s.concatenate r).trace :=
      Equiv.natSumNatEquivNat.symm.tsum_eq
        (fun i => ⟪(s.concatenate r).source i, (s.concatenate r).target i⟫_ℂ)
    _ = _ := s.summable_trace.tsum_sum r.summable_trace

omit [CompleteSpace H] in
theorem smul_trace (s : NuclearSeries ι H H) (z : ℂ) :
    (s.smul z).trace = z * s.trace := by
  simp only [trace, smul, inner_smul_right, tsum_mul_left]

omit [CompleteSpace H] in
theorem adjoint_trace (s : NuclearSeries ι H H) :
    s.adjoint.trace = star s.trace := by
  calc
    _ = ∑' i, star ⟪s.source i, s.target i⟫_ℂ :=
      tsum_congr fun i => (inner_conj_symm _ _).symm
    _ = _ := tsum_star.symm

theorem mapTarget_trace_eq_mapSource_trace (s : NuclearSeries ι H K) (B : K →L[ℂ] H) :
    (s.mapTarget B).trace = (s.mapSource B).trace := by
  apply tsum_congr
  intro i
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

def tail (s : NuclearSeries ℕ H K) (n : ℕ) : NuclearSeries ℕ H K where
  target i := s.target (i + n)
  source i := s.source (i + n)
  summable_cost := (summable_nat_add_iff n).mpr s.summable_cost

omit [CompleteSpace H] in
theorem tail_operator (s : NuclearSeries ℕ H K) (n : ℕ) :
    (s.tail n).operator =
      s.operator - ∑ i ∈ Finset.range n, InnerProductSpace.rankOne ℂ (s.target i) (s.source i) := by
  have h := s.summable_operators.sum_add_tsum_nat_add n
  change (∑' i, InnerProductSpace.rankOne ℂ (s.target (i + n)) (s.source (i + n))) = _
  rw [operator]
  exact eq_sub_of_add_eq' h

omit [CompleteSpace H] [CompleteSpace K] in
theorem tail_cost (s : NuclearSeries ℕ H K) (n : ℕ) :
    (s.tail n).cost = s.cost - ∑ i ∈ Finset.range n, ‖s.target i‖ * ‖s.source i‖ := by
  exact eq_sub_of_add_eq' (s.summable_cost.sum_add_tsum_nat_add n)

omit [CompleteSpace H] [CompleteSpace K] in
theorem tendsto_tail_cost (s : NuclearSeries ℕ H K) :
    Filter.Tendsto (fun n => (s.tail n).cost) Filter.atTop (nhds 0) := by
  simp_rw [tail_cost]
  simpa only [cost, sub_self] using (tendsto_const_nhds (x := s.cost)).sub
    (s.summable_cost.hasSum_iff_tendsto_nat.mp s.summable_cost.hasSum)

end HighDimensionalNeumannPolya.NuclearSeries
