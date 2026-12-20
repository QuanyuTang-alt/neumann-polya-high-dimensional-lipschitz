module

public import HighDimensionalNeumannPolya.AngularRowApproximation
public import HighDimensionalNeumannPolya.CollectiveCountLimit
public import HighDimensionalNeumannPolya.GridAccuracyTransfer

/-! Passage to the continuum in the comparison of the input counts
and the output counts. The thresholds approach the prescribed level
from above, so every continuum count uses a strict inequality. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {C : GridSource d} {a q g z : ℝ} {P : GridPrecision} {U : OrthogonalFrame d}

def angularDifference (ε : ℝ≥0) (ht : 0 < t) (l : ℝ) (T : FreeL2 d →L[ℂ] FreeL2 d) :=
  (∑ i : SignedSlot d, meanCount ε ht l ((AngularCountRow.input i).op T)) -
    ∑ i : SignedSlot d, meanCount ε ht l ((AngularCountRow.output i).op T)

theorem Quadrature.reorder (Q : Quadrature A)
    (h : (Q.grid C).Coarse C (unitWeyl d)) (v : GridWindow d ε a q t l)
    (M : Q.space →L[ℂ] Q.space) :
    (∑ i : SignedSlot d, Q.mean ε t l (Q.inputRow M i)) -
    (∑ i : SignedSlot d, Q.mean ε t l (Q.outputRow M i)) =
      (GridBand.primary h v).trialDifference M false := by
  unfold PrimaryGrid.trialDifference
  refine congrArg₂ (· - ·) ?_ rfl
  exact Equiv.sum_comp (inputShift (signedSteps d).length) (fun i =>
    Q.mean ε t l (gridInputTrial Q.basis Q.raw.y (signedSteps d) i M))

set_option maxHeartbeats 800000 in
theorem GridPrecision.IntegralTests.compare (b : P.IntegralTests C U ε a t)
    (s : GridSmallScale d g z) (hK : P.K ≤ d) (hr : GridCostRange d ε q)
    (v : GridWindow d ε a q t l) (hl : l < 2) :
    |angularDifference ε (v.bottom.trans_le v.level) l
      (originalCutoffNumerator (C.rotate U).cut (C.rotate U).nonneg ε v.root
        (v.bottom.trans_le v.level))| ≤ P.deviation C ε q (unitWeyl d) g z U := by
  let R := Quadrature.sequence (trialBand_compact (d:=d) ε t)
  have hf : Fine R := Quadrature.radius_sequence _
  have ht := v.bottom.trans_le v.level
  have h := hf.approximation (C.rotate U) v.root ht
  obtain ⟨r,hlim,hp,hc⟩ := RowApproximation.collective (h.input hf) (h.output hf) hf
    (by linarith only [b.large]) v.positive ht (show 0 < l by linarith only [v.low])
  have hu : Tendsto (fun n => l + r n) atTop (𝓝 l) := by simpa using hlim.const_add l
  apply le_of_tendsto hc.abs
  filter_upwards [b.accurate hf,hu.eventually (ge_mem_nhds hl)] with n hn hn'
  have vn : GridWindow d ε a q t (l+r n) :=
    {v with low := v.low.trans (le_add_of_nonneg_right (hp n)), high := hn'}
  exact ((R n).reorder hn.coarse vn _ ▸ hn.compare s hK hr vn false :
    |(∑ i : SignedSlot d, (R n).mean ε t (l+r n)
        ((R n).inputRow (((R n).grid (C.rotate U)).trial (C.rotate U) ε a t) i)) -
      ∑ i : SignedSlot d, (R n).mean ε t (l+r n)
        ((R n).outputRow (((R n).grid (C.rotate U)).trial (C.rotate U) ε a t) i)| ≤ _)

end HighDimensionalNeumannPolya
