module

public import HighDimensionalNeumannPolya.FiniteQuadrature

/-! Tensor products of partitions, using the maximum metric. -/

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
variable  [SFinite (volume : Measure X)] (Q : Quadrature A)

def square : Quadrature (A ×ˢ A) where
  ι := Q.ι × Q.ι
  ξ i := (Q.ξ i.1, Q.ξ i.2)
  cell i := Q.cell i.1 ×ˢ Q.cell i.2
  radius := Q.radius
  compact := Q.compact.prod Q.compact
  mem i := ⟨Q.mem _,Q.mem _⟩
  measurable i := (Q.measurable _).prod (Q.measurable _)
  positive i := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_pos (Q.positive _).ne' (Q.positive _).ne'
  subset i _ h := ⟨Q.subset _ h.1,Q.subset _ h.2⟩
  disjoint i j h := Set.disjoint_left.mpr fun _ hx hy => h (Prod.ext
    (Classical.byContradiction fun hn => Set.disjoint_left.mp (Q.disjoint _ _ hn) hx.1 hy.1)
    (Classical.byContradiction fun hn => Set.disjoint_left.mp (Q.disjoint _ _ hn) hx.2 hy.2))
  cover := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae Q.cover,
      Measure.quasiMeasurePreserving_snd.ae Q.cover] with z h k hz
    obtain ⟨i,hi⟩ := h hz.1
    obtain ⟨j,hj⟩ := k hz.2
    exact ⟨(i,j),hi,hj⟩
  near i z hz := by
    rw [Prod.dist_eq]
    exact max_le (Q.near _ _ hz.1) (Q.near _ _ hz.2)

theorem square_mass (i j : Q.ι) : volume.real (Q.square.cell (i,j)) =
    volume.real (Q.cell i) * volume.real (Q.cell j) :=
  measureReal_prod_prod _ _

end Quadrature
end HighDimensionalNeumannPolya
