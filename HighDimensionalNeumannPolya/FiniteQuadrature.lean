module

public import HighDimensionalNeumannPolya.PositionKernelRows
public import Mathlib.Order.Disjointed
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Positive-volume measurable cells, sampled inside a fixed compact
frequency set. Degenerate cells are removed without changing integrals. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {X : Type} [MetricSpace X] [MeasureSpace X] [BorelSpace X] {A : Set X}

structure Quadrature (A : Set X) where
  ι : Type
  [finite : Fintype ι]
  ξ : ι → X
  cell : ι → Set X
  radius : ℝ
  compact : IsCompact A
  mem : ∀ i, ξ i ∈ A
  measurable : ∀ i, MeasurableSet (cell i)
  positive : ∀ i, 0 < volume (cell i)
  subset : ∀ i, cell i ⊆ A
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  cover : ∀ᵐ x ∂volume, x ∈ A → ∃ i, x ∈ cell i
  near : ∀ i, ∀ x ∈ cell i, dist (ξ i) x ≤ radius

attribute [instance] Quadrature.finite

namespace Quadrature

theorem exists_radius (h : IsCompact A) {r : ℝ} (hr : 0 < r) :
    ∃ Q : Quadrature A, Q.radius = r := by
  classical
  obtain ⟨s,hs,hfin,hcov⟩ := finite_cover_balls_of_compact h hr
  let := hfin.fintype
  let I := Fin (Fintype.card s)
  let e : I ≃ s := (Fintype.equivFin s).symm
  let D := fun i : I => A ∩ ball (e i).val r
  let W := disjointed D
  have hm (i : I) : MeasurableSet (D i) := h.measurableSet.inter measurableSet_ball
  have hw (i : I) : MeasurableSet (W i) := by
    rw [show W = disjointed D from rfl,disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hm j).compl)
  have hu : ∀ᵐ x ∂volume, ∀ i, x ∈ W i → 0 < volume (W i) := by
    apply ae_all_iff.mpr
    intro i
    by_cases ht : volume (W i) = 0
    · filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ W i} = 0 by simpa using ht)] with x hx
      exact fun hx' => (hx hx').elim
    exact Eventually.of_forall fun _ _ => bot_lt_iff_ne_bot.mpr ht
  let J := {i : I // 0 < volume (W i)}
  refine ⟨{
    ι := J, ξ := fun i => (e i.val).val, cell := fun i => W i.val, radius := r,
    compact := h, mem := fun i => hs (e _).property, measurable := fun i => hw i.val,
    positive := fun i => i.property,
    subset := fun i x hx => (disjointed_subset D i.val hx).1,
    disjoint := fun i j hij => disjoint_disjointed D (mt Subtype.ext hij),
    cover := ?_, near := ?_ },rfl⟩
  · filter_upwards [hu] with x hx hA
    have hx' : x ∈ ⋃ i, disjointed D i := by
      rw [iUnion_disjointed]
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hA)
      obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
      exact mem_iUnion.mpr ⟨i,hA,by rw [hi]; exact hxy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    exact ⟨⟨i,hx i hi⟩,hi⟩
  intro i x hx
  rw [dist_comm]
  exact (mem_ball.mp (disjointed_subset D i.val hx).2).le

def sequence (h : IsCompact A) (n : ℕ) : Quadrature A :=
  (exists_radius h (show 0 < ((n:ℝ)+1)⁻¹ by positivity)).choose

theorem radius_sequence (h : IsCompact A) :
    Tendsto (fun n => (sequence h n).radius) atTop (𝓝 0) := by
  have he (n : ℕ) : (sequence h n).radius = ((n:ℝ)+1)⁻¹ :=
    (exists_radius h (show 0 < ((n:ℝ)+1)⁻¹ by positivity)).choose_spec
  simp_rw [he]
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Quadrature
end HighDimensionalNeumannPolya
