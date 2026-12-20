module

public import HighDimensionalNeumannPolya.PowerCap
public import HighDimensionalNeumannPolya.PrimaryGrid

/-! Constants independent of the dimension can all be bounded by d
once the temperature floor and the translation width have been fixed. -/

@[expose] public noncomputable section
open Filter
open scoped NNReal
namespace HighDimensionalNeumannPolya

structure GridCostRange (d : ℕ) (ε : ℝ≥0) (q : ℝ) : Prop where
  large : 100 ≤ (d:ℝ)
  positive : 0 < (ε:ℝ)
  bottom : 0 < q
  width : (ε:ℝ)⁻¹ ≤ (d:ℝ)
  level : (q * min 1 (q/2))⁻¹ ≤ (d:ℝ)
  inactive : ((1/2)*q^2)⁻¹ ≤ (d:ℝ)
  density : cellDensityConstant 24 ≤ (d:ℝ)
  mesh : gridStep⁻¹ ≤ (d:ℝ)
  scales : gridScaleTotal ≤ (d:ℝ)
  single : singleStripConstant ≤ (d:ℝ)
  pair : pairStripConstant ≤ (d:ℝ)
  line : RowDirection.factor ε q ≤ (d:ℝ)

variable {d : ℕ} {ε : ℝ≥0} {q : ℝ}

theorem gridCostRange_eventually (he : 0 < (ε:ℝ)) (hq : 0 < q) :
    ∀ᶠ d in atTop, GridCostRange d ε q := by
  have hu (x : ℝ) : ∀ᶠ d : ℕ in atTop, x ≤ (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [hu 100,hu (ε:ℝ)⁻¹,hu (q * min 1 (q/2))⁻¹,hu ((1/2)*q^2)⁻¹,
    hu (cellDensityConstant 24),hu gridStep⁻¹,hu gridScaleTotal,hu singleStripConstant,
    hu pairStripConstant,hu (RowDirection.factor ε q)] with d hd h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨hd,he,hq,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

namespace GridCostRange
variable (h : GridCostRange d ε q)
include h

theorem two : 2 ≤ (d:ℝ) := by linarith only [h.large]

theorem num (x : ℝ) (h₁ : 0 ≤ x := by norm_num) (h₂ : x ≤ 100 := by norm_num) :
    PowerCap d 1 1 x := PowerCap.of_le h.two h₁ (h₂.trans h.large)

theorem dim : PowerCap d 1 1 d := PowerCap.of_le h.two (Nat.cast_nonneg d) le_rfl

theorem stepCap : PowerCap d 1 1 gridStep⁻¹ :=
  PowerCap.of_le h.two (inv_nonneg.mpr gridStep_pos.le) h.mesh

theorem slice : PowerCap d 6 1 (sliceWidth d ε)⁻¹ := by
  have he := PowerCap.of_le h.two (inv_nonneg.mpr h.positive.le) h.width
  rw [sliceWidth,inv_div,div_div_eq_mul_div,div_eq_mul_inv]
  exact ((h.num 16).left ((h.dim.add (h.num 1)).pow 2)).left he

theorem cell {t : ℝ} (ht : q ≤ t) {n : ℕ} (hn : n ≤ 2) :
    PowerCap d 170 1 (primaryCellFactor d ε t n) := by
  have hu := PowerCap.of_le h.two (cellDensityConstant_pos 24).le h.density
  have hq := h.bottom
  have he : (t * min 1 (t/2))⁻¹ ≤ (d:ℝ) := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity : 0 < q * min 1 (q/2))
      (show q * min 1 (q/2) ≤ t * min 1 (t/2) by have := hq.trans_le ht; gcongr)).trans
        (by rw [one_div]; exact h.level)
  have hp : 0 < t := hq.trans_le ht
  have hh := PowerCap.of_le h.two (by positivity) he
  exact (((hu.left (h.slice.pow 27)).left (hh.pow n)).left (h.stepCap.pow (2*n))).raise (by omega)

end GridCostRange
end HighDimensionalNeumannPolya
