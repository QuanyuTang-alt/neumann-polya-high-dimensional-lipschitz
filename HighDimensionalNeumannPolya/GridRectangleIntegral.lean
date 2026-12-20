module

public import HighDimensionalNeumannPolya.GridRowSums

/-! A finite sum on the selected rectangles can be integrated before
or after selecting. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace HighDimensionalNeumannPolya

variable {ι κ P : Type*} {Y : ι → NoiseSpace} {Z : κ → NoiseSpace}
    {S : Finset ι} {T : Finset κ}

namespace GridLevel

variable (e : GridLevel) (a : NoiseIndex)

theorem rectangleSum_nonneg {f : Finset ι → Finset κ → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ e.rectangleSum a Y Z S T f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (hf _ _) le_rfl

theorem rectangleSum_mono {f g : Finset ι → Finset κ → ℝ}
    (hf : ∀ i ∈ frequencyCells Y S e.left, ∀ j ∈ frequencyCells Z T e.right, e.picks a i j →
      f (frequencyCell Y S e.left i) (frequencyCell Z T e.right j) ≤
        g (frequencyCell Y S e.left i) (frequencyCell Z T e.right j)) :
    e.rectangleSum a Y Z S T f ≤ e.rectangleSum a Y Z S T g := by
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  by_cases h : e.picks a i j
  · rw [ite_eq_left h, ite_eq_left h]
    exact hf i hi j hj h
  · rw [ite_eq_right h, ite_eq_right h]

variable [MeasurableSpace P] {μ : Measure P}

theorem integrable_rectangleSum {f : Finset ι → Finset κ → P → ℝ}
    (hf : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun x => e.rectangleSum a Y Z S T (fun i j => f i j x)) μ := by
  unfold rectangleSum
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  by_cases h : e.picks a i j
  · simp only [h, ite_true]
    exact hf _ _
  · simp only [h, ite_false]
    exact integrable_zero _ _ _

theorem integral_rectangleSum {f : Finset ι → Finset κ → P → ℝ}
    (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ x, e.rectangleSum a Y Z S T (fun i j => f i j x) ∂μ) =
      e.rectangleSum a Y Z S T (fun i j => ∫ x, f i j x ∂μ) := by
  let g (i j : NoiseIndex) (x : P) :=
    if e.picks a i j then f (frequencyCell Y S e.left i) (frequencyCell Z T e.right j) x else 0
  have hg (i j : NoiseIndex) : Integrable (g i j) μ := by
    by_cases h : e.picks a i j
    · simp only [g,h,ite_true]; exact hf _ _
    · simp only [g,h,ite_false]; exact integrable_zero _ _ _
  unfold rectangleSum
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hg i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : e.picks a i j <;> simp [g,h]

end GridLevel
end HighDimensionalNeumannPolya
