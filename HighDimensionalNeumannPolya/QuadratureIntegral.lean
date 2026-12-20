module

public import HighDimensionalNeumannPolya.QuadratureSample
public import HighDimensionalNeumannPolya.QuadratureProduct

/-! Convergence of the positive quadrature sums. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {X : Type} [MetricSpace X] [MeasureSpace X] [BorelSpace X]
  {A : Set X}
namespace Quadrature
variable [IsFiniteMeasureOnCompacts (volume : Measure X)]
  (Q : Quadrature A) (f : X → ℝ)

def sum := ∑ i, volume.real (Q.cell i) * f (Q.ξ i)

omit [BorelSpace X] in
theorem cell_lt_top (i : Q.ι) : volume (Q.cell i) < ∞ :=
  (measure_mono (Q.subset i)).trans_lt Q.compact.measure_lt_top

omit [BorelSpace X] in
theorem integral_sample : (∫ x, Q.sample f x) = Q.sum f := by
  unfold sample sum
  rw [integral_finsetSum _ (fun i _ => (integrable_indicator_iff (Q.measurable i)).mpr
    (integrableOn_const (Q.cell_lt_top i).ne))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (Q.measurable i),setIntegral_const,smul_eq_mul]

theorem sum_one : Q.sum (fun _ => 1) = volume.real A := by
  rw [← integral_sample,← setIntegral_one_eq_measureReal,← integral_indicator Q.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards [Q.cover] with x hx
  by_cases h : x ∈ A
  · obtain ⟨i,hi⟩ := hx h
    rw [Q.sample_cell _ hi,indicator_of_mem h]
  rw [Q.sample_of_notMem _ h,indicator_of_notMem h]

variable {R : ℕ → Quadrature A}

theorem tendsto_sum (hr : Tendsto (fun n => (R n).radius) atTop (𝓝 0))
    (hf : ContinuousOn f A) :
    Tendsto (fun n => (R n).sum f) atTop (𝓝 (∫ x in A, f x)) := by
  have ha := (R 0).compact
  obtain ⟨M,hM⟩ := ha.exists_bound_of_continuousOn hf
  simp_rw [← integral_sample,← integral_indicator ha.measurableSet]
  exact tendsto_integral_of_dominated_convergence (A.indicator fun _ => max M 0)
    (fun n => ((R n).sample_stronglyMeasurable f).aestronglyMeasurable)
    ((integrable_indicator_iff ha.measurableSet).mpr (integrableOn_const ha.measure_lt_top.ne))
    (fun n => Eventually.of_forall ((R n).sample_bound f (le_max_right _ _)
      (fun x hx => (hM x hx).trans (le_max_left _ _))))
    (ae_tendsto_sample f hr hf)

variable [SFinite (volume : Measure X)]

omit [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)] in
theorem square_sum (g : X → X → ℝ) :
    Q.square.sum (fun z => g z.1 z.2) = ∑ i, ∑ j,
      volume.real (Q.cell i) * volume.real (Q.cell j) * g (Q.ξ i) (Q.ξ j) := by
  unfold sum
  change (∑ ij : Q.ι × Q.ι, volume.real (Q.square.cell ij) * g (Q.ξ ij.1) (Q.ξ ij.2)) = _
  simp_rw [Fintype.sum_prod_type,square_mass]

end Quadrature
end HighDimensionalNeumannPolya
