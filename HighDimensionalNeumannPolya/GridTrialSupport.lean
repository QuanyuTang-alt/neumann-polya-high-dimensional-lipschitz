module

public import HighDimensionalNeumannPolya.GridTrialRows
public import HighDimensionalNeumannPolya.PrimaryGridBracket
public import HighDimensionalNeumannPolya.PrimaryDiagonalCountInputs
public import HighDimensionalNeumannPolya.CentralAnalyticDenominator

/-! The actual signed-step outputs and the final central row have
the supports used by the conditional inverse estimates. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

abbrev signedSteps (d : ℕ) := primarySignedSteps (List.finRange d)
abbrev SignedSlot (d : ℕ) := PrimarySlots (signedSteps d).length

variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (G : PrimaryGrid d ι H)

theorem signedSteps_active (hd : 0 < d) (i : SignedSlot d) (z : Point d)
    (hz : primaryOutputWeight (signedSteps d) i z ≠ 0) :
    RowDirection.active (primaryRowLabel (signedSteps d) i) z
      (physicalCentralCutoff ((d:ℝ)/2) z) := by
  cases h : primaryRowLabel (signedSteps d) i with
  | none =>
    exact physicalCentralCutoff_eq_one_on_central hd z
      (primaryCompleteOutputWeight_central_support i h z hz)
  | some q =>
    change 1/16 ≤ signedPrimaryCoordinate q z
    by_contra he
    apply hz
    rw [primaryOutputWeight_eq_label,h]
    exact primaryHighWeight_zero_low _ _ _ (lt_of_not_ge he).le

namespace PrimaryGrid

def CentralPenalty : Prop :=
  ∀ a, G.m a = physicalCentralCutoff ((d:ℝ)/2) (G.y a)

variable {G} {Z : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem CentralPenalty.output (hc : G.CentralPenalty) (i : SignedSlot d) {a : ι}
    (ha : ¬ G.active (primaryRowLabel (signedSteps d) i) a) :
    gridOutput G.b G.y (signedSteps d) i (G.b a) = 0 := by
  have he : primaryOutputWeight (signedSteps d) i (G.y a) = 0 := by
    by_contra h
    apply ha
    rw [active,hc a]
    exact signedSteps_active ((by decide : 0 < 24).trans_le G.dimension) i (G.y a) h
  rw [gridOutput,basisDiag_apply,Function.comp_apply,he,Complex.ofReal_zero,zero_smul]

omit [CompleteSpace H] in
theorem CentralPenalty.block (hc : G.CentralPenalty) (Z : H →L[ℂ] H) (i j : SignedSlot d)
    {a : ι} (ha : ¬ G.active (primaryRowLabel (signedSteps d) j) a) :
    gridTrial G.b G.y (signedSteps d) i j Z (G.b a) = 0 := by
  rw [gridTrial,gridRotated,sum_apply]
  apply Finset.sum_eq_zero
  intro n _
  simp only [mul_apply_eq_comp,gridRotationBlock,basisDiag_apply,map_smul,gridEndpointTrial,
    hc.output j ha,map_zero,smul_zero]

theorem CentralPenalty.admissible (hc : G.CentralPenalty) (hz : IsSelfAdjoint Z)
    (i : SignedSlot d) :
    G.Admissible (primaryRowLabel (signedSteps d) i)
      (gridDiagonalTrial G.b G.y (signedSteps d) Z i) :=
  ⟨(ContinuousLinearMap.isSelfAdjoint_iff').mpr (gridTrial_adjoint _ _ _ hz i i),
    fun _ ha => hc.block Z i i ha⟩

theorem CentralPenalty.smallSupport (hc : G.CentralPenalty) (Z : H →L[ℂ] H) :
    G.SmallSupport (primaryRowLabel (signedSteps d)) (gridOffTrial G.b G.y (signedSteps d) Z) := by
  intro i j a ha
  rw [gridOffTrial_entry]
  split
  · rfl
  · exact hc.block Z j i ha

end PrimaryGrid
end HighDimensionalNeumannPolya
