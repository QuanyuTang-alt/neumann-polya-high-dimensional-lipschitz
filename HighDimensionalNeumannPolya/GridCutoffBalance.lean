module

public import HighDimensionalNeumannPolya.PacketCellBound
public import HighDimensionalNeumannPolya.GridWeightedMass

/-! Choice of the truncation scale. The angular overlap leaves three
powers of the level scale after the pair estimate. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {d : ℕ}

namespace ParameterSlice

def rowFactor (s : ParameterSlice d 24) :=
  8 * singleStripConstant * s.cellFactor 1

def pairFactor (s : ParameterSlice d 24) :=
  64 * pairStripConstant * s.cellFactor 2

theorem rowFactor_pos (s : ParameterSlice d 24) : 0 < s.rowFactor :=
  mul_pos (mul_pos (by norm_num) singleStripConstant_pos) (s.cellFactor_pos _)

theorem pairFactor_pos (s : ParameterSlice d 24) : 0 < s.pairFactor :=
  mul_pos (mul_pos (by norm_num) pairStripConstant_pos) (s.cellFactor_pos _)

theorem balance_cell_cost (s : ParameterSlice d 24) {h b : ℝ} (hh : 0 < h) (hb : 0 < b)
    (m X Y : ℝ) :
    8 * (b * h⁻¹ ^ 4)⁻¹ * (singleStripConstant * (s.cellFactor 1 * m * h⁻¹^2) * X) +
    64 * (b * h⁻¹ ^ 4)^4 * (pairStripConstant * (s.cellFactor 2 * m * h⁻¹^4) * Y) =
      s.rowFactor * b⁻¹ * h^2 * (m * X) +
      s.pairFactor * b^4 * h⁻¹^20 * (m * Y) := by
  unfold rowFactor pairFactor
  field_simp

def comparisonCost (s : ParameterSlice d 24) (b L g X Y : ℝ) :=
  s.rowFactor * gridRowConstant L * b⁻¹ * X +
    s.pairFactor * gridLinkConstant L g * b ^ 4 * Y

theorem comparisonCost_nonneg (s : ParameterSlice d 24) {b L g X Y : ℝ}
    (hb : 0 < b) (hL : 4 ≤ L) (hg : 0 < g) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ s.comparisonCost b L g X Y := by
  have h₁ := s.rowFactor_pos
  have h₂ := s.pairFactor_pos
  have h₃ := gridRowConstant_pos hL
  have h₄ := gridLinkConstant_pos hL hg
  unfold comparisonCost
  positivity

theorem balance_grid_cost (s : ParameterSlice d 24) (e : GridLevel)
    {b L g X Y : ℝ} (hb : 0 < b) (hL : 4 ≤ L) (hg : 0 < g) (hy : 0 ≤ Y) :
    s.rowFactor * b⁻¹ * e.scale^2 * (gridRowConstant L * e.scale⁻¹ * X) +
      s.pairFactor * b^4 * e.scale⁻¹^20 * (gridLinkConstant L g * e.scale^23 * Y) ≤
      e.scale * s.comparisonCost b L g X Y := by
  have he := e.scale_pos
  unfold comparisonCost
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · field_simp
  have heq : s.pairFactor * b^4 * e.scale⁻¹^20 * (gridLinkConstant L g * e.scale^23 * Y) =
      e.scale ^ 3 * (s.pairFactor * gridLinkConstant L g * b ^ 4 * Y) := by
    field_simp
  rw [heq]
  have h₁ := s.pairFactor_pos
  have h₂ := gridLinkConstant_pos hL hg
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one he.le e.scale_le (by decide)) (by positivity)

end ParameterSlice
end HighDimensionalNeumannPolya
