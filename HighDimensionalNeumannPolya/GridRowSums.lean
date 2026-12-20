module

public import HighDimensionalNeumannPolya.GridLevel

/-! The cost from a single endpoint is summed by the number of its
partners. Each frequency is counted only in its own cell. -/

@[expose] public noncomputable section
open scoped Classical
namespace HighDimensionalNeumannPolya

variable {ι κ : Type*} {Y : ι → NoiseSpace} {Z : κ → NoiseSpace}
    {S : Finset ι} {T : Finset κ} {L : ℝ}

namespace GridLevel

variable (e : GridLevel)

def rectangleSum {A : Type*} [AddCommMonoid A] (a : NoiseIndex) (Y : ι → NoiseSpace)
    (Z : κ → NoiseSpace) (S : Finset ι) (T : Finset κ) (f : Finset ι → Finset κ → A) : A :=
  ∑ i ∈ frequencyCells Y S e.left, ∑ j ∈ frequencyCells Z T e.right,
    if e.picks a i j then f (frequencyCell Y S e.left i) (frequencyCell Z T e.right j) else 0

theorem rectangleSum_swap {A : Type*} [AddCommMonoid A] (a : NoiseIndex)
    (f : Finset ι → Finset κ → A) :
    e.rectangleSum a Y Z S T f = e.reverse.rectangleSum a Z Y T S (fun t s => f s t) := by
  unfold rectangleSum
  rw [Finset.sum_comm]
  simp only [reverse_left, reverse_right, picks_swap]

theorem rectangleSum_add {A : Type*} [AddCommMonoid A] (a : NoiseIndex)
    (f g : Finset ι → Finset κ → A) :
    e.rectangleSum a Y Z S T (fun i j => f i j + g i j) =
      e.rectangleSum a Y Z S T f + e.rectangleSum a Y Z S T g := by
  unfold rectangleSum
  have he (p : Prop) [Decidable p] (x y : A) :
      (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  simp only [he, Finset.sum_add_distrib]

theorem rectangleSum_mul (a : NoiseIndex) (r : ℝ) (f : Finset ι → Finset κ → ℝ) :
    e.rectangleSum a Y Z S T (fun i j => r * f i j) =
      r * e.rectangleSum a Y Z S T f := by
  unfold rectangleSum
  simp only [Finset.mul_sum, mul_ite, mul_zero]

theorem rectangleSum_row (Y : ι → NoiseSpace) (S : Finset ι)
    (hL : 4 ≤ L) (hZ : ∀ j ∈ T, ‖Z j‖ + 7 ≤ L)
    {a : NoiseIndex} (ha : a ∈ activeParameterGrid e.level)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    e.rectangleSum a Y Z S T (fun s _ => ∑ i ∈ s, f i) ≤
      gridTubeCost 24 gridStep L (4*L) * e.scale⁻¹ * ∑ i ∈ S, f i := by
  unfold rectangleSum
  rw [← frequencyCell_sum Y S e.left f, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hb := e.partner_count hL hZ ha i
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => hf i)
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ e.scale_pos).mpr hb

theorem rectangleSum_both_rows (hL : 4 ≤ L)
    (hY : ∀ i ∈ S, ‖Y i‖ + 7 ≤ L) (hZ : ∀ j ∈ T, ‖Z j‖ + 7 ≤ L)
    {a : NoiseIndex} (ha : a ∈ activeParameterGrid e.level)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    e.rectangleSum a Y Z S T (fun s t => (∑ i ∈ s, f i) + ∑ j ∈ t, g j) ≤
      gridTubeCost 24 gridStep L (4*L) * e.scale⁻¹ * ((∑ i ∈ S, f i) + ∑ j ∈ T, g j) := by
  rw [rectangleSum_add e a (fun s _ => ∑ i ∈ s, f i) (fun _ t => ∑ j ∈ t, g j), mul_add]
  refine add_le_add (e.rectangleSum_row Y S hL hZ ha f hf) ?_
  rw [rectangleSum_swap, ← e.reverse_scale]
  exact e.reverse.rectangleSum_row Z T hL hY (by rwa [reverse_level]) g hg

end GridLevel
end HighDimensionalNeumannPolya
