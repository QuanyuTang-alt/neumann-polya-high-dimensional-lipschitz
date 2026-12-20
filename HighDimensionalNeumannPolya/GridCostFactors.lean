module

public import HighDimensionalNeumannPolya.GridCostRange

/-! Polynomial powers in the strip and two-point estimates. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
namespace GridCostRange

variable {d : ℕ} {ε : ℝ≥0} {q g L r t : ℝ} (h : GridCostRange d ε q)
include h

theorem tube (hl : PowerCap d 6 1 L) (hr : PowerCap d 6 1 r) :
    PowerCap d 225 1 (gridTubeCost 24 gridStep L r) := by
  unfold gridTubeCost
  simp only [div_eq_mul_inv]
  have h₁ := ((h.num 2).left (hl.left h.stepCap)).add (h.num 4)
  have h₂ := ((h.num 2).left (hr.left h.stepCap)).add (h.num 7)
  exact h₁.left (h₂.pow 24)

theorem rows : PowerCap d 249 1 (gridRowConstant (2*d)) := by
  have h₁ := (h.num 2).left h.dim
  exact ((h.num 34).pow 24).left
    (h.tube (h₁.raise (by decide)) (((h.num 4).left h₁).raise (by decide)))

theorem links (hg : 0 < g) (hg' : g⁻¹ ≤ d) :
    PowerCap d 273 1 (gridLinkConstant (2*d) g) := by
  have h₁ := (h.num 2).left h.dim
  have h₂ := PowerCap.of_le h.two (inv_nonneg.mpr hg.le) hg'
  have h₃ := PowerCap.of_le h.two gridStep_pos.le (gridStep_le.trans (by linarith only [h.two]))
  unfold gridLinkConstant
  simp only [div_eq_mul_inv]
  exact (h.tube ((h₁.left ((h.num 2).left h₁)).left h₂)
    (((h.num 8).left (h₁.pow 2)).left h₂)).left (((h.num 2).left h₃).pow 24)

theorem weak (i : RowDirection d) : PowerCap d 100 1 (PhysicalRow.weakCost i ε q) := by
  have hf : 0 ≤ RowDirection.factor ε q := by
    have := primaryDensityCost_nonneg zero_lt_one
    have := primaryDensityCost_nonneg h.positive
    have := rowHeight_pos h.bottom
    have := h.bottom
    unfold RowDirection.factor
    positivity
  have hm := h.dim.mono (by positivity : 0 ≤ (RowDirection.degree i:ℝ))
    (Nat.cast_le.mpr (RowDirection.degree_le i))
  have hc := ((PowerCap.of_le h.two hf h.line).left (((h.num 2).add hm).pow 48)).mono
    (RowDirection.cost_nonneg i ε h.bottom) (RowDirection.cost_le i h.positive h.bottom)
  have hu := PowerCap.of_le h.two singleStripConstant_pos.le h.single
  have ht := PowerCap.of_le h.two (by have := h.bottom; positivity) h.inactive
  exact ((hu.left hc).add ht).raise (by decide)

end GridCostRange
end HighDimensionalNeumannPolya
