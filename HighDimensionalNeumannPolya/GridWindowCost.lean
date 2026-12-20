module

public import HighDimensionalNeumannPolya.GridWindow
public import HighDimensionalNeumannPolya.GridRowReference
public import HighDimensionalNeumannPolya.GridAngularSymbols

/-! Both inverse errors and the polynomial denominator expansion
are bounded independently of the number of cells. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}

namespace GridBand
variable {D : GridBand d ι H} {C : GridSource d} {q l w : ℝ}

set_option maxHeartbeats 850000 in
theorem Coarse.row_reference (h : D.Coarse C w) (v : GridWindow d ε a q t l)
    (hu : TraceCap d 200 (C.S*w) (D.rootLoss C ε a t)) (i : SignedSlot d) :
    PowerCap d 461 (C.S*w)
      ((primary h v).refCost (D.mat C.p)
        (gridDiagonalTrial D.b D.y (signedSteps d) (D.trial C ε a t) i)
        (outputOffset D.y (freeWeight ε a t D.y) i)) := by
  have he : (ε:ℝ) ≤ 1 := by linarith only [v.small]
  have ht : |t| ≤ d := (abs_of_pos (v.bottom.trans_le v.level)).le.trans v.top
  have hl : |l| ≤ d := by rw [abs_of_pos (by linarith only [v.low])]; exact v.high.trans h.two
  obtain ⟨ha,hb⟩ := h.trial_reference he ht v.root v.upper v.large hu
  have hr := ha.row hb h.large i (h.symbols.output i) (h.symbols.block i)
  exact hr.side (D.self_mat C.int_p C.p_real) h.norm (primary_diagonal h v i) (basisDiag_self _ _)
    (h.symbols.squareCost he ht hl)

end GridBand
end HighDimensionalNeumannPolya
