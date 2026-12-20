module

public import HighDimensionalNeumannPolya.DiluteRegion
public import HighDimensionalNeumannPolya.SpatialProfile

/-! Convert plateau sizes to bounds on the two spatial integrals
in the diagonal trace. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
variable {S : Opens (Point d)}

include hf in
theorem spaceMass_lower (hfin : volume (Ω : Set (Point d)) < ∞) (hs : S ≤ Ω)
    (h : ∀ x ∈ (S : Set (Point d)), f x = 1) :
    volume.real (S : Set (Point d)) ≤ spaceMass Ω f := by
  have hi : IntegrableOn (fun x => f x ^ 2) (Ω : Set (Point d)) := by
    apply (integrableOn_const (C:=(1:ℝ)) hfin.ne).mono'
      (hf.smooth.continuous.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change f x ^ 2 ≤ 1
    nlinarith [hf.le_one x,hf.nonneg x]
  refine le_trans ?_ (setIntegral_mono_set hi (Eventually.of_forall fun x => sq_nonneg _)
    (s:=(S : Set (Point d))) (Eventually.of_forall hs))
  rw [← setIntegral_one_eq_measureReal]
  exact le_of_eq (setIntegral_congr_fun S.isOpen.measurableSet fun x hx => by rw [h x hx,one_pow])

include hf in
theorem derivativeMass_upper (hs : volume (S : Set (Point d)) < ∞) (h : Supported Ω S f) :
    derivativeMass Ω f ≤ L^2 * volume.real (S : Set (Point d)) := by
  have hb (x : Point d) : ‖spatialCutoffQ0 Ω f x‖ ≤
      (S : Set (Point d)).indicator (fun _ => L^2) x := by
    rw [spatialCutoffQ0]
    by_cases ho : x ∈ (Ω : Set (Point d))
    · rw [indicator_of_mem ho,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ (S : Set (Point d))
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf.gradient_le _) 2
      rw [indicator_of_notMem hx,(h x ho hx).2,norm_zero]
      norm_num
    rw [indicator_of_notMem ho,norm_zero]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have ha := (integrable_and_norm_integral_le_indicator_bound volume S.isOpen.measurableSet hs
    hf.measurable_coefficients.2.1.aestronglyMeasurable hb).2
  rw [derivativeMass,← integral_indicator Ω.isOpen.measurableSet]
  have he (x : Point d) : ‖spatialCutoffQ0 Ω f x‖ = spatialCutoffQ0 Ω f x :=
    Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  simp_rw [he] at ha
  exact ha

end Dilute
end HighDimensionalNeumannPolya
