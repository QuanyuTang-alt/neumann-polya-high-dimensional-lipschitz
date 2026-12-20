module

public import HighDimensionalNeumannPolya.GridBandCosts
public import HighDimensionalNeumannPolya.GridTotalDisplacement

/-! Angular decomposition of the four basic kinds of sampled words. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
namespace GridBand
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {D : GridBand d ι H} {C : GridSource d} {f h : ι → ℝ} {g R M N m : ℝ}
open GridSource

structure Bounds (D : GridBand d ι H) (C : GridSource d) (g R m : ℝ) : Prop where
  gap : 0 < g
  radius : 0 ≤ R
  coords : ∀ k i, |gridAxis D.y k i| ≤ R
  hs : 0 ≤ m
  p : GridFarBound D.b D.y g (D.mat C.p) m
  q : GridFarBound D.b D.y g (D.mat C.q) m
  r : ∀ i, GridFarBound D.b D.y g (D.mat (C.r i)) m
  norm : ‖D.mat C.p‖ ≤ 2

set_option maxHeartbeats 1100000

namespace Pair
variable (hp : D.Pair f h R M) (H₀ : D.Bounds C g R m) (q : PrimaryRotationFactor d)
include hp H₀

theorem main_split :
    GridSplit D.b D.y (4*g) (gridBracket D.b (D.piece f h C.p) (primaryRotationFactorValue q ∘ D.y))
      (C.mainSmall g M q.1.1) (C.mainTrace g M) (2*(R*(R*m))) := by
  have hg := H₀.gap
  have ha := (gridBracket_factor_trace D.b D.y (D.piece f h C.plateau) q).trans
    (mul_le_mul_of_nonneg_left (hp.axis C hg _) rotationTraceConstant_nonneg)
  have hv := (hp.piece_far H₀.radius H₀.p).four hg
  have hb := hv.angular_smooth (show 0 < 4*g by positivity) q.1.1
    (signedRotationProfile_angular q.1.2 q.2) ha (hp.position C)
  refine hb.mono le_rfl ?_ le_rfl
  unfold mainTrace
  gcongr
  · exact rotationTraceConstant_nonneg
  · exact hp.nonneg
  · exact C.axis_le_axes hg _

theorem displacement_split :
    GridSplit D.b D.y g (gridBracket D.b (gridDisplacement D.b D.y (D.piece f h C.p))
      (primaryRotationFactorValue q ∘ D.y))
      (12*lipschitz*g*C.shift g M) (C.shiftTrace g R M)
      (d*(4*(2*R*(2*R*(R*(R*m)))))) := by
  rw [show primaryRotationFactorValue q ∘ D.y = signedRotationProfile q.1.2 q.2 ∘ gridAxis D.y q.1.1 by rfl]
  have hv : ∑ i, traceNorm (gridBracket D.b (D.piece f h C.plateau) (gridAxis D.y i)) ≤
      C.axes g * M := by
    refine (Finset.sum_le_sum (fun i _ => hp.axis C H₀.gap i)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (axisPrice_sum _ _ H₀.gap) hp.nonneg
  exact (hp.piece_far H₀.radius H₀.p).displacement_total H₀.gap q.1.1
    (signedRotationProfile_angular q.1.2 q.2) H₀.radius H₀.coords hv (hp.position C)

theorem gradient_split :
    GridSplit D.b D.y g (gridBracket D.b (gridGradient D.b D.y (fun i => D.piece f h (C.r i)))
      (primaryRotationFactorValue q ∘ D.y))
      (12*lipschitz*g*(12*g*(Real.sqrt d*C.price*M))) (C.vectorTrace g R M)
      (d*(4*(2*R*(R*(R*m))))) := by
  rw [show primaryRotationFactorValue q ∘ D.y = signedRotationProfile q.1.2 q.2 ∘ gridAxis D.y q.1.1 by rfl]
  exact gridGradient_total (fun i => hp.piece_far H₀.radius (H₀.r i)) H₀.gap q.1.1
    (signedRotationProfile_angular q.1.2 q.2) H₀.radius H₀.coords (hp.vector C)

theorem scalar_split :
    GridSplit D.b D.y g (gridBracket D.b (D.piece f h C.q) (primaryRotationFactorValue q ∘ D.y))
      (12*lipschitz*g*(C.price*M)) (8*(C.price*M)) (2*(R*(R*m))) := by
  rw [show primaryRotationFactorValue q ∘ D.y = signedRotationProfile q.1.2 q.2 ∘ gridAxis D.y q.1.1 by rfl]
  have ha := signedRotationProfile_angular q.1.2 q.2
  exact (hp.piece_far H₀.radius H₀.q).angular (ψ:=signedRotationProfile q.1.2 q.2) H₀.gap (hp.scalar C) q.1.1
    ha.nonneg ha.bound ha.lip

end Pair
end GridBand
end HighDimensionalNeumannPolya
