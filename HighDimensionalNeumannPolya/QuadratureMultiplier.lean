module

public import HighDimensionalNeumannPolya.QuadratureSample

/-! Sample a bounded symbol on the partition, leaving its original
values elsewhere. Uniform continuity on the compact band suffices
for operator-norm convergence of these multipliers. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {A : Set (Point d)}
namespace Quadrature
variable (Q : Quadrature A)

def replace (m : BoundedSymbol (Point d)) : BoundedSymbol (Point d) := by
  classical
  let U := ⋃ i, Q.cell i
  have hu : MeasurableSet U := MeasurableSet.iUnion Q.measurable
  refine ⟨U.piecewise (Q.sample m.symbol) m.symbol,
    Measurable.piecewise hu (Q.sample_stronglyMeasurable _).measurable m.measurable,
    m.bound,fun x => ?_⟩
  by_cases hx : x ∈ U
  · rw [piecewise_eq_of_mem _ _ _ hx]
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [Q.sample_cell _ hi]
    exact m.norm_le _
  rw [piecewise_eq_of_notMem _ _ _ hx]
  exact m.norm_le _

theorem replace_cell (m : BoundedSymbol (Point d)) {i : Q.ι} {x : Point d}
    (hx : x ∈ Q.cell i) : (Q.replace m).symbol x = m.symbol (Q.ξ i) := by
  classical
  have h : x ∈ ⋃ j, Q.cell j := mem_iUnion.mpr ⟨i,hx⟩
  simp only [replace,piecewise_eq_of_mem _ _ _ h,Q.sample_cell _ hx]

theorem replace_none (m : BoundedSymbol (Point d)) {x : Point d}
    (hx : x ∉ ⋃ i, Q.cell i) : (Q.replace m).symbol x = m.symbol x := by
  classical
  simp only [replace,piecewise_eq_of_notMem _ _ _ hx]

theorem operator_difference (m n : BoundedSymbol (Point d)) {r : ℝ}
    (hr : 0 ≤ r) (he : ∀ x, ‖m.symbol x - n.symbol x‖ ≤ r) :
    ‖m.operator volume - n.operator volume‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (m.operator volume f) (n.operator volume f),
    m.operator_coeFn volume f,n.operator_coeFn volume f] with x h hm hn
  rw [h,Pi.sub_apply,hm,hn,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

variable {R : ℕ → Quadrature A}

theorem replace_tendsto (hr : Tendsto (fun n => (R n).radius) atTop (𝓝 0))
    (m : BoundedSymbol (Point d)) (hm : ContinuousOn m.symbol A) :
    Tendsto (fun n => ((R n).replace m).operator volume) atTop (𝓝 (m.operator volume)) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr'
  obtain ⟨s,hs,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((R 0).compact.uniformContinuousOn_of_continuous hm) (r/2) (half_pos hr')
  filter_upwards [hr.eventually (ge_mem_nhds hs)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (operator_difference _ _ (half_pos hr').le ?_) (half_lt_self hr')
  intro x
  by_cases hx : x ∈ ⋃ i, (R n).cell i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [(R n).replace_cell m hi,← dist_eq_norm]
    exact h _ ((R n).mem i) _ ((R n).subset _ hi) (((R n).near _ _ hi).trans hn)
  rw [(R n).replace_none m hx,sub_self,norm_zero]
  exact (half_pos hr').le

end Quadrature
end HighDimensionalNeumannPolya
