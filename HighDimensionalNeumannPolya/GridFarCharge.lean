module

public import HighDimensionalNeumannPolya.GridPowerComparison

/-! The far term pays for every row even with no exponential gain. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
namespace GridCostRange
variable {d : ℕ} {ε : ℝ≥0} {q : ℝ} (h : GridCostRange d ε q)
include h

theorem slotCap (i : SignedSlot d) : PowerCap d 3 1 (slotSize i) := by
  have he := h.dim.mono (by positivity : 0 ≤
    (RowDirection.degree (primaryRowLabel (signedSteps d) i):ℝ))
    (Nat.cast_le.mpr (RowDirection.degree_le _))
  rw [slotSize,← slotDegree,Nat.cast_add,Nat.cast_one]
  exact (h.num 2).add (he.add (h.num 1))

theorem slotSum : PowerCap d 153 1 (∑ i : SignedSlot d, slotSize i^50) := by
  have ht : PowerCap d 3 1 ((Finset.univ : Finset (SignedSlot d)).card:ℝ) := by
    rw [Finset.card_univ,signedSlots_card]
    push_cast
    exact h.slots
  exact ht.sum (fun i _ => (h.slotCap i).pow 50) zero_le_one

theorem far_charge (hu : slotFactor ε q ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    2 * (8*slotFactor ε q * (12*d*((d:ℝ)^300)^2 * r * (∑ i : SignedSlot d, slotSize i^50)^2)) +
      (d:ℝ)^199999*r ≤ (d:ℝ)^200000*r := by
  have ht := PowerCap.of_le h.two (zero_le_one.trans (slotFactor_ge h.positive h.bottom)) hu
  have hh := (((h.num 12).left h.dim).left ((PowerCap.val h.two 300).pow 2)).left
    (PowerCap.unit h.two hr)
  have hc := (h.num 2).left (((h.num 8).left ht).left (hh.right (h.slotSum.pow 2)))
  have hn := (PowerCap.val h.two 199999).left (PowerCap.unit h.two hr)
  exact (hc.add hn).bound

end GridCostRange
end HighDimensionalNeumannPolya
