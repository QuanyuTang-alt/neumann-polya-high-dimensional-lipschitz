module

public import HighDimensionalNeumannPolya.GridRectangleEntries

/-! The charges for individual endpoints and interactions have different
scale exponents. We keep both bounds separate until the final cutoff. -/

@[expose] public noncomputable section
open scoped Classical
namespace HighDimensionalNeumannPolya

variable {ι κ : Type*} {Y : ι → NoiseSpace} {Z : κ → NoiseSpace}
    {S : Finset ι} {T : Finset κ} {L g : ℝ}

def gridRowConstant (L : ℝ) := 34^24 * gridTubeCost 24 gridStep L (4*L)
def gridLinkConstant (L g : ℝ) :=
  gridTubeCost 24 gridStep (L * (2*L) / g) (8 * L^2 / g) * (2*gridStep)^24

theorem gridRowConstant_pos (hL : 4 ≤ L) : 0 < gridRowConstant L := by
  have h : 0 < L := by linarith
  have := gridStep_pos
  unfold gridRowConstant gridTubeCost
  positivity

theorem gridLinkConstant_pos (hL : 4 ≤ L) (hg : 0 < g) : 0 < gridLinkConstant L g := by
  have h : 0 < L := by linarith
  have := gridStep_pos
  unfold gridLinkConstant gridTubeCost
  positivity

namespace GridLevel
variable (e : GridLevel)

theorem weighted_row_mass (hL : 4 ≤ L)
    (hY : ∀ i ∈ S, ‖Y i‖ + 7 ≤ L) (hZ : ∀ j ∈ T, ‖Z j‖ + 7 ≤ L)
    (f : ι → ℝ) (w : κ → ℝ) (hf : ∀ i, 0 ≤ f i) (hw : ∀ j, 0 ≤ w j) :
    (∑ a ∈ activeParameterGrid e.level, gridMass e.level a *
      e.rectangleSum a Y Z S T (fun s t => (∑ i ∈ s, f i) + ∑ j ∈ t, w j)) ≤
      gridRowConstant L * e.scale⁻¹ * ((∑ i ∈ S, f i) + ∑ j ∈ T, w j) := by
  apply (Finset.sum_le_sum (s := activeParameterGrid e.level) fun a ha =>
    mul_le_mul_of_nonneg_left (e.rectangleSum_both_rows hL hY hZ ha f w hf hw)
      (gridMass_nonneg e.level a)).trans
  rw [← Finset.sum_mul]
  have hsp := e.scale_pos
  have he : 0 ≤ gridTubeCost 24 gridStep L (4*L) := by
    have h : 0 < L := by linarith
    have := gridStep_pos
    unfold gridTubeCost
    positivity
  refine (mul_le_mul_of_nonneg_right (activeGrid_mass e.level) (mul_nonneg
    (mul_nonneg he (by positivity)) (add_nonneg (Finset.sum_nonneg fun i _ => hf i)
      (Finset.sum_nonneg fun j _ => hw j)))).trans_eq ?_
  unfold gridRowConstant
  ring

theorem weighted_link_mass (hL : 4 ≤ L)
    (hY : ∀ i ∈ S, ‖Y i‖ + 7 ≤ L) (hZ : ∀ j ∈ T, ‖Z j‖ + 7 ≤ L)
    (k : Fin 24) (hg : 0 < g) (f : ι → κ → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (hgap : ∀ i ∈ S, ∀ j ∈ T, f i j ≠ 0 → g ≤ |(Y i - Z j) k|) :
    (∑ a ∈ activeParameterGrid e.level, gridMass e.level a *
      e.rectangleSum a Y Z S T (fun s t => ∑ i ∈ s, ∑ j ∈ t, f i j)) ≤
      gridLinkConstant L g * e.scale^23 * ∑ i ∈ S, ∑ j ∈ T, f i j := by
  simp only [rectangleSum_content, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases h : f i j = 0
  · simp [h]
  have hb := mul_le_mul_of_nonneg_right (e.selected_entry_mass hL (hY i hi)
    (hZ j hj) k hg (hgap i hi j hj h)) (hf i j)
  rw [Finset.sum_mul] at hb
  simpa only [ite_mul, mul_ite, zero_mul, mul_zero, gridLinkConstant] using hb

end GridLevel
end HighDimensionalNeumannPolya
