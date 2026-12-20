module

public import HighDimensionalNeumannPolya.PrimaryFreePacket
public import HighDimensionalNeumannPolya.CoordinateSlice

/-! Averaging on the full primary box. The same law applies to each
link, even when the gap coordinates differ between links. The diagonal
offsets need not have a particular sign, so the estimate includes the
elliptic diagonal with zero offset. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

def primaryCellFactor (d : ℕ) (ε : ℝ≥0) (t : ℝ) (q : ℕ) :=
  cellDensityConstant 24 * (sliceWidth d ε)⁻¹ ^ 27 * (t * min 1 (t/2))⁻¹ ^ q *
    gridStep⁻¹ ^ (2*q)

def primaryPairCost (d : ℕ) (ε : ℝ≥0) (t b L g X Y : ℝ) :=
  2^24 * (gridScaleTotal * (8 * singleStripConstant * primaryCellFactor d ε t 1 *
    gridRowConstant L * b⁻¹ * X + 64 * pairStripConstant * primaryCellFactor d ε t 2 *
      gridLinkConstant L g * b^4 * Y))

variable {d : ℕ} {ι ι' K J : Type} [Countable ι] [Countable ι']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
  {ε : ℝ≥0} {t eig : ℝ}

theorem FreePacket.primary_pair_average (D : FreePacket d ι K) (E : FreePacket d ι' J)
    (hd : 24 ≤ d) (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1)
    (ht : 0 < t) (heig : 1/2 ≤ eig) {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1)
    (S : Finset ι) (T : Finset ι') {b L : ℝ} (hb : 0 < b) (hL : 4 ≤ L)
    (hy : ∀ i ∈ S, ‖D.y i‖ + 8 ≤ L) (hz : ∀ j ∈ T, ‖E.y j‖ + 8 ≤ L)
    (k : Fin d) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, ⟪D.F i,U (E.F j)⟫_ℂ ≠ 0 → g ≤ |(D.y i - E.y j) k|) :
    (∫ r, capNorm (D.freeLink E ε t eig U S T r) ∂primaryLaw d ε) ≤
      primaryPairCost d ε t b L g (D.mass S + E.mass T) (D.linkMass E U S T) := by
  refine primary_average_via_slice hε hε' ht heig (noiseCoordinates hd k)
    (capNorm_continuous.measurable.comp (D.freeLink_measurable E ε t eig U S T))
    (fun _ => capNorm_nonneg _) (fun _ => capNorm_le_dim _) ?_
  intro r hr
  let s := coordinateSlice hε hε' ht heig (noiseCoordinates hd k) hr
  have hn : ‖s.r‖ ≤ 1 := primaryWidths_norm hε' hr
  have hm (y : Point d) (h : ‖y‖ + 8 ≤ L) : ‖s.project y‖ + 7 ≤ L := by
    linarith only [hn,h,s.projection_bound y]
  refine D.active_pair_average E s hu S T hb hL (fun i hi => hm _ (hy i hi))
    (fun j hj => hm _ (hz j hj)) 0 hg ?_
  intro i j hij
  change g ≤ |((noiseEmbedding (noiseCoordinates hd k)).toContinuousLinearMap.adjoint
    (D.y i + r) - (noiseEmbedding (noiseCoordinates hd k)).toContinuousLinearMap.adjoint
      (E.y j + r)) 0|
  rw [← map_sub, add_sub_add_right_eq_sub, noiseEmbedding_adjoint, noiseCoordinates_zero]
  exact hgap i j hij

end HighDimensionalNeumannPolya
