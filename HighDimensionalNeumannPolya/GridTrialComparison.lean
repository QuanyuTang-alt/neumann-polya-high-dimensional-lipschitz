module

public import HighDimensionalNeumannPolya.GridSplitComparison
public import HighDimensionalNeumannPolya.GridTrialSupport
public import HighDimensionalNeumannPolya.GridRotatedSplit

/-! Comparison of the original and auxiliary trial counts with
the signed and central row counts. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

def signedSize (d : ℕ) := ((d:ℝ)*2+1)^2
def signedCharge (w : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ)
    (i j : SignedSlot d) := rotationBlockCharge (signedSteps d) i (w i j)

theorem signedSlots_card (d : ℕ) : Fintype.card (SignedSlot d) = 2*d+1 := by
  unfold SignedSlot
  rw [primarySlots_card,signedSteps,primarySignedSteps_length,List.length_finRange]

theorem signedSize_bound (i : SignedSlot d) :
    rotationBlockSize (signedSteps d) i ≤ signedSize d := by
  have h : (primaryRowStage (signedSteps d).length i:ℝ) ≤ 2*d := by
    have ht := primaryRowStage_le (signedSteps d).length i
    have he : (signedSteps d).length = 2*d := by
      rw [signedSteps,primarySignedSteps_length,List.length_finRange]
    exact_mod_cast ht.trans_eq he
  unfold signedSize rotationBlockSize
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem signedCharge_nonneg {w : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ}
    (hw : ∀ i j q, 0 ≤ w i j q) (i j : SignedSlot d) : 0 ≤ signedCharge w i j := by
  apply Finset.sum_nonneg
  intro n _
  unfold rotationRowCharge
  exact List.sum_nonneg fun a ha => by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    exact hw _ _ _

namespace PrimaryGrid
variable {G : PrimaryGrid d ι H} {Z U : H →L[ℂ] H} {r g u T Q s m R : ℝ}
  {w : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ}

def trialDifference (G : PrimaryGrid d ι H) (Z : H →L[ℂ] H) (f : Bool) :=
  (∑ n, G.mean f (gridInputTrial G.b G.y (signedSteps d) n Z)) -
  ∑ i, G.mean false (gridDiagonalTrial G.b G.y (signedSteps d) Z i)

set_option maxHeartbeats 1200000 in
theorem compare_trial (hc : G.CentralPenalty) (hz : IsSelfAdjoint Z)
    (hb : ∀ i j : SignedSlot d, i ≠ j → ∀ p : PrimaryRotationFactor d,
      GridSplit G.b G.y g
        (gridBracket G.b (gridEndpointTrial G.b G.y (signedSteps d) i j Z)
          (primaryRotationFactorValue p ∘ G.y)) (w i j p) R m)
    (hw : ∀ i j p, 0 ≤ w i j p) (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hb₁ : signedSize d * R ≤ s)
    (hb₂ : (2*d+1:ℝ) * ((2*d+1) * (d*(signedSize d * R))) ≤ s)
    (hu : ‖U‖ ≤ 1) (a : SignedSlot d → ι → ℝ)
    (hv : ∀ i, G.cost (primaryRowLabel (signedSteps d) i) ≤ u)
    (href : ∀ i, G.refCost U (gridDiagonalTrial G.b G.y (signedSteps d) Z i) (a i) +
      3 * (∑ j, (signedCharge w j i + signedCharge w i j)) ≤ s)
    (hr : 0 < r) (hg : 0 < g) (hu' : 0 ≤ u) (ht : 0 < T) (hq : 1 ≤ Q) (f : Bool) :
    |G.trialDifference Z f| ≤
      G.error (SignedSlot d) r g u T Q s (d*(signedSize d*m)^2) +
      G.blockCharge (primaryRowLabel (signedSteps d)) (signedCharge w) := by
  unfold trialDifference
  rw [← coupled_trial _ _ hz]
  apply compare_splits (hc.admissible hz) (gridOffTrial_self _ _ _ hz)
    (by intro i; rw [gridOffTrial_entry,ite_eq_left rfl]) (hc.smallSupport Z) _
    (signedCharge_nonneg hw) (mul_nonneg (sq_nonneg _) hR) (mul_nonneg (sq_nonneg _) hm)
    hb₁ _ hu a hv href hr hg hu' ht hq
  · intro i j hij
    rw [gridOffTrial_entry,ite_eq_right hij]
    exact (GridSplit.rotated (hb i j hij) hR hm (signedSteps d) hij).mono le_rfl
      (mul_le_mul_of_nonneg_right (signedSize_bound i) hR)
      (mul_le_mul_of_nonneg_right (signedSize_bound i) hm)
  · rw [signedSlots_card]
    push_cast
    exact hb₂

end PrimaryGrid
end HighDimensionalNeumannPolya
