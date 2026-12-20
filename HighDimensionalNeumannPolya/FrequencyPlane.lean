module

public import HighDimensionalNeumannPolya.FourierKernel
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
The genuine frequency-ball plane vectors represent inverse Fourier
evaluation. Bessel's inequality will control finite restriction traces.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem frequencyPlane_memLp (R : ℝ≥0) (y : Point d) :
    MemLp ((Metric.closedBall 0 (R : ℝ)).indicator
      (fun ξ => forwardPhase ξ y)) 2 volume := by
  have hc : MemLp ((Metric.closedBall (0 : Point d) (R : ℝ)).indicator
      (fun _ => (1 : ℂ)))
      2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℂ)
      (Or.inr (isCompact_closedBall 0 (R : ℝ)).measure_ne_top)
  apply hc.of_le
    ((continuous_forwardPhase y).aestronglyMeasurable.indicator measurableSet_closedBall)
  exact Filter.Eventually.of_forall fun ξ => by
    by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ) <;> simp [h, norm_forwardPhase]

def frequencyPlane (R : ℝ≥0) (y : Point d) : frequencySpace (d := d) R :=
  ⟨(frequencyPlane_memLp R y).toLp _, by
    filter_upwards [(frequencyPlane_memLp R y).coeFn_toLp] with ξ hξ hn
    rw [hξ]
    have h : ξ ∉ Metric.closedBall 0 (R : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    exact Set.indicator_of_notMem h _⟩

theorem frequencyPlane_coeFn (R : ℝ≥0) (y : Point d) :
    (frequencyPlane R y).val =ᵐ[volume]
      (Metric.closedBall 0 (R : ℝ)).indicator (fun ξ => forwardPhase ξ y) :=
  (frequencyPlane_memLp R y).coeFn_toLp

theorem norm_frequencyPlane_sq (R : ℝ≥0) (y : Point d) :
    ‖frequencyPlane R y‖ ^ 2 = volume.real (Metric.closedBall (0 : Point d) R) := by
  change ‖(frequencyPlane R y).val‖ ^ 2 = _
  have hi : (⟪(frequencyPlane R y).val, (frequencyPlane R y).val⟫_ℂ).re =
      ‖(frequencyPlane R y).val‖ ^ 2 := by
    change RCLike.re ⟪(frequencyPlane R y).val, (frequencyPlane R y).val⟫_ℂ = _
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [← hi, L2.inner_def]
  change RCLike.re (∫ ξ, inner ℂ ((frequencyPlane R y).val ξ)
    ((frequencyPlane R y).val ξ)) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ)
      (frequencyPlane R y).val (frequencyPlane R y).val)]
  calc
    _ = ∫ ξ, (Metric.closedBall (0 : Point d) (R : ℝ)).indicator
        (fun _ => (1 : ℝ)) ξ := by
      apply integral_congr_ae
      filter_upwards [frequencyPlane_coeFn R y] with ξ hp
      rw [hp]
      by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
      · simp [h, inner_self_eq_norm_sq_to_K, norm_forwardPhase]
      · simp [h]
    _ = _ := by
      rw [integral_indicator measurableSet_closedBall]
      simp

theorem inner_frequencyPlane (R : ℝ≥0) (y : Point d)
    (f : frequencySpace (d := d) R) :
    ⟪frequencyPlane R y, f⟫_ℂ = 𝓕⁻ (f.val : Point d → ℂ) y := by
  change ⟪(frequencyPlane R y).val, f.val⟫_ℂ = _
  rw [L2.inner_def, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards [frequencyPlane_coeFn R y, frequencySpace_hasSupport f] with ξ hp hf
  rw [hp]
  by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [Set.indicator_of_mem h, RCLike.inner_apply, forwardPhase,
      Circle.starRingEnd_addChar, neg_neg]
    change f.val ξ * ((Real.fourierChar ⟪ξ, y⟫_ℝ : Circle) : ℂ) =
      ((Real.fourierChar ⟪ξ, y⟫_ℝ : Circle) : ℂ) * f.val ξ
    exact mul_comm _ _
  · have hn : (R : ℝ) < ‖ξ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
    simp [h, hf hn]

theorem finite_inverseFourier_bessel {ι : Type*} (R : ℝ≥0)
    (e : ι → frequencySpace (d := d) R) (he : Orthonormal ℂ e)
    (s : Finset ι) (y : Point d) :
    ∑ i ∈ s, ‖𝓕⁻ ((e i).val : Point d → ℂ) y‖ ^ 2 ≤
      volume.real (Metric.closedBall (0 : Point d) R) := by
  simp_rw [← inner_frequencyPlane]
  have h := he.sum_inner_products_le (s := s) (frequencyPlane R y)
  simpa only [norm_inner_symm, norm_frequencyPlane_sq] using h

end HighDimensionalNeumannPolya.ComplexNeumann
