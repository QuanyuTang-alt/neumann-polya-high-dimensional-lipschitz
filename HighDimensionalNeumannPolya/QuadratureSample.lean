module

public import HighDimensionalNeumannPolya.FiniteQuadrature

/-! The simple functions of a quadrature converge almost everywhere.
Their supports and a common bound are controlled by the compact set. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {X : Type} [MetricSpace X] [MeasureSpace X]
  {A : Set X}
namespace Quadrature
variable {E : Type} [NormedAddCommGroup E]
  (Q : Quadrature A) (f : X → E) {x : X}

def sample (x : X) := ∑ i, (Q.cell i).indicator (fun _ => f (Q.ξ i)) x

theorem sample_cell {i : Q.ι} (hx : x ∈ Q.cell i) : Q.sample f x = f (Q.ξ i) := by
  classical
  rw [sample,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact indicator_of_mem hx _
  intro j _ h
  exact indicator_of_notMem (Set.disjoint_left.mp (Q.disjoint _ _ h.symm) hx) _

theorem sample_none (hx : ¬ ∃ i, x ∈ Q.cell i) : Q.sample f x = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hy => hx ⟨i,hy⟩) _

theorem sample_of_notMem (hx : x ∉ A) : Q.sample f x = 0 :=
  Q.sample_none f fun ⟨_,hi⟩ => hx (Q.subset _ hi)

theorem sample_stronglyMeasurable : StronglyMeasurable (Q.sample f) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    stronglyMeasurable_const.indicator (Q.measurable i)

theorem sample_bound {C : ℝ} (hc : 0 ≤ C) (h : ∀ y ∈ A, ‖f y‖ ≤ C) (x : X) :
    ‖Q.sample f x‖ ≤ A.indicator (fun _ => C) x := by
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    by_cases hi : ∃ i, x ∈ Q.cell i
    · obtain ⟨i,hi⟩ := hi
      rw [Q.sample_cell f hi]
      exact h _ (Q.mem _)
    rw [Q.sample_none f hi,norm_zero]
    exact hc
  rw [Q.sample_of_notMem f hx,norm_zero,indicator_of_notMem hx]

variable {R : ℕ → Quadrature A}

theorem ae_cover (R : ℕ → Quadrature A) :
    ∀ᵐ x ∂volume, ∀ n, x ∈ A → ∃ i, x ∈ (R n).cell i :=
  ae_all_iff.mpr fun n => (R n).cover

theorem ae_tendsto_sample (hr : Tendsto (fun n => (R n).radius) atTop (𝓝 0))
    (hf : ContinuousOn f A) :
    ∀ᵐ x ∂volume, Tendsto (fun n => (R n).sample f x) atTop (𝓝 (A.indicator f x)) := by
  filter_upwards [ae_cover R] with x hx
  by_cases ha : x ∈ A
  · choose i hi using fun n => hx n ha
    simp_rw [fun n => (R n).sample_cell f (hi n),indicator_of_mem ha]
    refine (hf x ha).tendsto.comp (show Tendsto (fun n => (R n).ξ (i n)) atTop (𝓝[A] x) from
      tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (R n).mem (i n)⟩)
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (R n).near _ _ (hi n)) hr)
  simp_rw [fun n => (R n).sample_of_notMem f ha,indicator_of_notMem ha]
  exact tendsto_const_nhds

end Quadrature
end HighDimensionalNeumannPolya
