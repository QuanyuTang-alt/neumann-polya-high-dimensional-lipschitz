module

public import HighDimensionalNeumannPolya.DiluteEnvelope

/-! Integrate the common kernel bound first in the base frequency
and then in the displacement. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter ProbabilityTheory
open scoped Topology
variable {ι : Type} [Fintype ι] {S : Opens (Point d)} {s : ℝ≥0}
  {q : ι → BoundedSymbol (Point d)} {M : ℝ}

theorem lintegral_recenter {F : Point d → Point d → ℝ}
    (hF : Continuous (fun p : Point d × Point d => F p.1 p.2)) :
    (∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (F ξ η)) =
      ∫⁻ v, ∫⁻ η, ENNReal.ofReal (F (η+v) η) := by
  have hs (η : Point d) :
      (∫⁻ ξ, ENNReal.ofReal (F ξ η)) = ∫⁻ v, ENNReal.ofReal (F (η+v) η) :=
    (lintegral_add_left_eq_self (μ:=volume) (fun ξ => ENNReal.ofReal (F ξ η)) η).symm
  rw [lintegral_lintegral_swap (f:=fun ξ η => ENNReal.ofReal (F ξ η))
    (ENNReal.measurable_ofReal.comp hF.measurable).aemeasurable]
  simp_rw [hs]
  apply lintegral_lintegral_swap
  exact (ENNReal.measurable_ofReal.comp
    (hF.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst)).measurable).aemeasurable

namespace Dilute
variable {C : ℝ}

def heatSize (S : Opens (Point d)) (hs : volume (S : Set (Point d)) < ∞) :=
  unitWeyl d * heatPairing (1/8) (domainIndicator S hs)

theorem heatSize_nonneg (hd : 0 < d) (hs : volume (S : Set (Point d)) < ∞) :
    0 ≤ heatSize S hs := mul_nonneg (unitWeyl_pos hd).le (heatPairing_nonneg _ _)

theorem envelope_integral (h : HeatDensityFamily S M q) (hd : 0 < d)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hs : volume (S : Set (Point d)) < ∞) :
    (∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (envelope q C ξ η)) ≤
      ENNReal.ofReal (overlapCost * C * M^2 * heatSize S hs) := by
  have hw := unitWeyl_pos hd
  have ho := overlapCost_pos
  let c := overlapCost * unitWeyl d * C
  have hc : 0 ≤ c := by unfold c; positivity
  rw [lintegral_recenter (envelope_cont h C)]
  have hI := h.spectrum_average (1/8)
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal (c * (heatSymbol (1/8) v * densitySpectrum q v)) := by
      apply lintegral_mono
      intro v
      have hn := densitySpectrum_nonneg q v
      have hp := poly_pos v
      simp only [envelope,add_sub_cancel_left]
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_positiveShell_mul_shift v).mul_const (poly v * (C * densitySpectrum q v)))
        (Eventually.of_forall fun η => mul_nonneg (mul_nonneg
          (positiveShell_nonneg _ _) (positiveShell_nonneg _ _)) (by positivity)),integral_mul_const]
      apply ENNReal.ofReal_le_ofReal
      change positiveShellOverlap v * (poly v * (C * densitySpectrum q v)) ≤ _
      unfold c
      linarith only [mul_le_mul_of_nonneg_right (weighted_overlap hd v) (mul_nonneg hC hn)]
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI.integrable.const_mul c)
        (Eventually.of_forall fun v => mul_nonneg hc (mul_nonneg (heatSymbol_pos _ _).le
          (densitySpectrum_nonneg _ _))),integral_const_mul,hI.integral]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (h.pairing_le hM hs _) hc).trans_eq ?_
      unfold c heatSize
      ring

end Dilute
end HighDimensionalNeumannPolya
