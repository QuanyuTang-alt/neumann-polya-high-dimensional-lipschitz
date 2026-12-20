module

public import HighDimensionalNeumannPolya.WeakMeasurableNorm

/-! Joint measurability of strict upper counts. A count larger
than y is witnessed by a nearby member of one fixed countable
set of nuclear operators at a rational, slightly higher level. -/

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
variable [CompleteSpace H]

omit [SeparableSpace H] in
theorem upperCount_witness {S : Set (H →L[ℂ] H)} (hS : ∀ V ∈ S, IsTraceClass V)
    {T : H →L[ℂ] H} (hs : IsSelfAdjoint T) (hc : IsTraceClass T) (hd : T ∈ closure S)
    {l : ℝ} (hl : 0 < l) (y : ℝ) :
    y < upperCount T l ↔ ∃ V ∈ S, ∃ q : ℚ, y < upperCount V q ∧ ‖T-V‖ < (q:ℝ)-l := by
  constructor
  · intro h
    have ht : Tendsto (fun n : ℕ => l + 1 / ((n:ℝ)+1)) atTop (𝓝 l) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add l
    obtain ⟨n,hn⟩ := (upperCount_right hs hc hl ht (fun _ =>
      le_add_of_nonneg_right (by positivity))).exists
    let r := l + 1 / ((n:ℝ)+1)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show l < r from lt_add_of_pos_right _ (by positivity))
    obtain ⟨V,hV,hv⟩ := Metric.mem_closure_iff.mp hd _
      (lt_min (sub_pos.mpr hq) (sub_pos.mpr hq'))
    rw [dist_eq_norm,lt_min_iff] at hv
    refine ⟨V,hV,q,?_,hv.1⟩
    rw [← hn] at h
    exact h.trans_le (upperCount_shift_le (hS V hV) (hl.trans hq) hv.2.le)
  rintro ⟨V,_,q,h,hv⟩
  exact h.trans_le (upperCount_shift_le hc hl (by rw [norm_sub_rev]; exact hv.le))

theorem WeaklyMeasurableOperators.upper {A : P → H →L[ℂ] H} (h : WeaklyMeasurableOperators A)
    (hs : ∀ p, IsSelfAdjoint (A p)) (hc : ∀ p, IsTraceClass (A p)) {l : P → ℝ}
    (hm : Measurable l) (hl : ∀ p, 0 < l p) :
    Measurable (fun p => upperCount (A p) (l p)) := by
  obtain ⟨S,hS,hcS,hd⟩ := (traceClass_separable H).exists_countable_dense_subset
  apply measurable_of_Ioi
  intro y
  have he : (fun p => upperCount (A p) (l p)) ⁻¹' Ioi y =
      ⋃ V ∈ S, ⋃ q : ℚ, {p | y < upperCount V q ∧ ‖A p-V‖ < (q:ℝ)-l p} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
    exact upperCount_witness (fun _ hv => hS hv) (hs p) (hc p) (hd (hc p)) (hl p) y
  rw [he]
  refine MeasurableSet.biUnion hcS fun V _ => MeasurableSet.iUnion fun q => ?_
  rw [Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_const).inter
    (measurableSet_lt (h.sub (WeaklyMeasurableOperators.const V)).norm (measurable_const.sub hm))

end HighDimensionalNeumannPolya
