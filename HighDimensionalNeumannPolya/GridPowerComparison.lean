module

public import HighDimensionalNeumannPolya.GridResidualPower
public import HighDimensionalNeumannPolya.GridCharge

/-! Uniform finite comparison after all threshold choices. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
namespace PrimaryGrid
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {G : PrimaryGrid d ι H} {Z U : H →L[ℂ] H} {g B m : ℝ}
  {w : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ}

set_option maxHeartbeats 1000000 in
theorem compare_powers (h : GridCostRange d G.ε G.t₀) (hL : G.L = 2*d)
    (hc : G.CentralPenalty) (hz : IsSelfAdjoint Z)
    (hb : ∀ i j : SignedSlot d, i ≠ j → ∀ p : PrimaryRotationFactor d,
      GridSplit G.b G.y g
        (gridBracket G.b (gridEndpointTrial G.b G.y (signedSteps d) i j Z)
          (primaryRotationFactorValue p ∘ G.y)) (w i j p) ((d:ℝ)^700*B) ((d:ℝ)^1300*m))
    (hw : ∀ i j p, 0 ≤ w i j p) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hu : ‖U‖ ≤ 1) (a : SignedSlot d → ι → ℝ)
    (href : ∀ i, PowerCap d 461 B
      (G.refCost U (gridDiagonalTrial G.b G.y (signedSteps d) Z i) (a i)))
    (hg : 0 < g) (hi : g⁻¹ ≤ d) (f : Bool) :
    |G.trialDifference Z f| ≤
      (d:ℝ)⁻¹*B + 2*slotCharges G.ε G.t₀ w + (d:ℝ)^199999*m^2 := by
  let W := slotCharges G.ε G.t₀ w
  have hn : 0 ≤ W := slotCharges_nonneg G.positive G.bottom hw
  have hS := PowerCap.unit h.two (add_nonneg hB hn)
  have h₀ := hS.mono hB (le_add_of_nonneg_right hn)
  have h₁ := h.sizeCap.left ((PowerCap.val h.two 700).left h₀)
  have h₂ := h.slots.left (h.slots.left (h.dim.left h₁))
  have hd := h.dim.pos
  have hv (i : SignedSlot d) : G.cost (primaryRowLabel (signedSteps d) i) ≤ (d:ℝ)^100 :=
    (h.weak _).bound1
  have ht := compare_trial hc hz hb hw (by positivity) (by positivity)
    ((h₁.raise (by decide : 6+(700+0) ≤ 1000)).bound)
    ((h₂.raise (by decide : 3+(3+(1+(6+(700+0)))) ≤ 1000)).bound)
    hu a hv (fun i => by
      have hx := (href i).rescale (k:=0) (show B ≤ (d:ℝ)^0*(B+W) by
        rw [pow_zero,one_mul]; exact le_add_of_nonneg_right hn)
      have hy := hS.mono (Finset.sum_nonneg fun j _ => add_nonneg
        (signedCharge_nonneg hw j i) (signedCharge_nonneg hw i j))
        ((row_le_slotCharges G.positive G.bottom hw i).trans (le_add_of_nonneg_left hB))
      exact ((hx.add ((h.num 3).left hy)).raise (by decide : max (461+0) (1+0)+1 ≤ 1000)).bound)
    (show 0 < (d:ℝ)^40000 by positivity) hg (by positivity)
    (show 0 < (d:ℝ)^12000 by positivity) (one_le_pow₀ (n:=3000) h.dim.one_le) f
  rw [error,hL] at ht
  refine ht.trans ((add_le_add (h.residual G.level hg hi hS.nonneg hm)
    (G.blockCharge_le hw)).trans ?_)
  have he : (d:ℝ)⁻¹*W ≤ W :=
    mul_le_of_le_one_left hn (inv_le_one_of_one_le₀ h.dim.one_le)
  unfold W at *
  linarith only [he]

end PrimaryGrid
end HighDimensionalNeumannPolya
