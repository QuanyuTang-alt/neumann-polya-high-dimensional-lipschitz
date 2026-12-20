module

public import HighDimensionalNeumannPolya.PrimaryGridBracket
public import HighDimensionalNeumannPolya.RowReferenceCost

/-! Finite common-grid comparison before passage to the continuum.
The cost of the small trace part has coordinate weights, while large
dimension-dependent losses apply only to the separated remainder. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya
namespace PrimaryGrid

variable {d : ℕ} {ι ρ H : Type} [Fintype ι] [Fintype ρ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {G : PrimaryGrid d ι H}
  {W : ρ → H →L[ℂ] H} {D S : Copies ρ H →L[ℂ] Copies ρ H}
  {q : ρ → RowDirection d} {U : H →L[ℂ] H} {r g u T Q s N : ℝ}

set_option maxHeartbeats 1200000 in
theorem compare_full (hw : ∀ i, G.Admissible (q i) (W i))
    (hd : GridCoupling G.b G.y D g s N) (hs : IsSelfAdjoint S) (hz : G.SmallSupport q S)
    (hu : ‖U‖ ≤ 1) (a : ρ → ι → ℝ) (hv : ∀ i, G.cost (q i) ≤ u)
    (hc : ∀ i, G.refCost U (W i) (a i) + 3 * (∑ j, traceNorm (rowEntry S j i)) ≤ s)
    (hr : 0 < r) (hg : 0 < g) (hu' : 0 ≤ u) (ht : 0 < T) (hq : 1 ≤ Q) (f : Bool) :
    |G.coupled f W (D+S) - ∑ i, G.mean false (W i)| ≤
      G.error ρ r g u T Q s N + G.weightCost q S := by
  apply row_bracket hs hd.self (A:=G.row W) (fun i => G.measurable_op _)
    (fun i => G.self_op (hw i).self) f
  intro e
  rw [rowShift_eq]
  have hb (i : ρ) : G.refCost U (shifted W S e i) (a i) ≤ s := by
    exact (G.refCost_shift hu (W i) (signedMajorant S e i) (a i)).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left (signedMajorant_trace S e i)
        (by norm_num : (0:ℝ) ≤ 3)) _).trans (hc i))
  have hy := compare_residual hd (W:=shifted W S e) (fun i => hz.shift e i (W:=W) (hw i))
    hu a hv hb hr hg hu' ht hq f
  exact (abs_sub_le _ _ _).trans (add_le_add hy (hz.mean e hw))

end PrimaryGrid
end HighDimensionalNeumannPolya
