module

public import HighDimensionalNeumannPolya.PrimaryGrid
public import HighDimensionalNeumannPolya.CountIntegration

/-! Elimination of the residual block by the two diagonal references.
The output is the sum of the actual single-row expectations. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
namespace PrimaryGrid

variable {d : ℕ} {ι ρ H : Type} [Fintype ι] [Fintype ρ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] (G : PrimaryGrid d ι H)

def mean (q : Bool) (W : H →L[ℂ] H) :=
  ∫ p, negRealCount q (G.op W p) ∂G.law

def coupled (q : Bool) (W : ρ → H →L[ℂ] H) (D : Copies ρ H →L[ℂ] Copies ρ H) :=
  ∫ p, negRealCount q (rowFamily (G.row W) p - D) ∂G.law

def error (ρ : Type) [Fintype ρ] (r g u T Q s N : ℝ) :=
  gridComparisonCost d (Fintype.card ρ) G.ε G.t r G.L g u T Q s N

variable {G} {W : ρ → H →L[ℂ] H} {D : Copies ρ H →L[ℂ] Copies ρ H}
  {r g u T Q s N : ℝ} {q : ρ → RowDirection d} {U : H →L[ℂ] H}

theorem mean_sub {X Y : H →L[ℂ] H} {j : RowDirection d}
    (h : G.Admissible j X) (hy : IsSelfAdjoint Y)
    (hz : ∀ i, ¬ G.active j i → Y (G.b i) = 0) (f k : Bool) :
    |G.mean f (X+Y) - G.mean k X| ≤ G.countCost j * traceNorm Y := by
  apply abs_integral_difference (negRealCount_integrable f (G.measurable_op _)
    (G.self_op (h.self.add hy))) (negRealCount_integrable k (G.measurable_op _)
      (G.self_op h.self))
  have hh := h.count hy hz f k
  simp only [op,sub_sub] at hh
  exact hh

set_option maxHeartbeats 1400000 in
theorem compare_residual (h : GridCoupling G.b G.y D g s N)
    (hw : ∀ i, G.Admissible (q i) (W i)) (hu : ‖U‖ ≤ 1) (a : ρ → ι → ℝ)
    (hv : ∀ i, G.cost (q i) ≤ u) (hc : ∀ i, G.refCost U (W i) (a i) ≤ s)
    (hr : 0 < r) (hg : 0 < g) (hu' : 0 ≤ u) (ht : 0 < T) (hq : 1 ≤ Q) (f : Bool) :
    |G.coupled f W D - ∑ i, G.mean false (W i)| ≤ G.error ρ r g u T Q s N := by
  have hrw := h.comparison (A:=G.row W) G.dimension G.positive
    (G.small.trans (by norm_num)) (G.bottom.trans_le G.level) G.threshold hr G.radius G.bounded hg
    (fun i => (hw i).references hu (a i) (hv i)) hu' ht hc hq f
  have hi (i : ρ) : Integrable (fun p => negRealCount false (G.op (W i) p)) G.law :=
    negRealCount_integrable _ (G.measurable_op _) (G.self_op (hw i).self)
  have hj := coupledCount_integrable (μ:=G.law) f (A:=G.row W)
    (fun i => G.measurable_op (W i)) (fun i => G.self_op (hw i).self) h.self
  unfold coupled mean
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact abs_integral_difference hj (integrable_finsetSum _ (fun i _ => hi i)) hrw

end PrimaryGrid
end HighDimensionalNeumannPolya
