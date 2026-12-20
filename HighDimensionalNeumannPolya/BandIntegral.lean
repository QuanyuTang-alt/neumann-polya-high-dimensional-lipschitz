module

public import HighDimensionalNeumannPolya.TrialBandVolumes
public import HighDimensionalNeumannPolya.AxisDensityMoments
public import Mathlib.MeasureTheory.Group.Prod

/-! Integrating a continuous two-point cost over the physical band and
disintegrating by displacement. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def bandIntegral (ε : ℝ≥0) (t : ℝ) (f : Point d → Point d → ℝ) :=
  ∫ z in trialBand ε t ×ˢ trialBand ε t, f z.1 z.2 ∂volume.prod volume

variable {ε : ℝ≥0} {t : ℝ} {f g : Point d → Point d → ℝ}

theorem band_integrable (ε : ℝ≥0) (t : ℝ) (hf : Continuous (Function.uncurry f)) :
    IntegrableOn (Function.uncurry f) (trialBand ε t ×ˢ trialBand ε t) (volume.prod volume) :=
  hf.continuousOn.integrableOn_compact ((trialBand_compact ε t).prod (trialBand_compact ε t))

theorem bandIntegral_eq (ε : ℝ≥0) (t : ℝ) (hf : Continuous (Function.uncurry f)) :
    bandIntegral ε t f = ∫ ξ in trialBand ε t, ∫ η in trialBand ε t, f ξ η :=
  setIntegral_prod _ (band_integrable ε t hf)

theorem bandIntegral_swap (ε : ℝ≥0) (t : ℝ) (f : Point d → Point d → ℝ) :
    bandIntegral ε t (fun ξ η => f η ξ) = bandIntegral ε t f :=
  setIntegral_prod_swap _ _ (Function.uncurry f)

theorem bandIntegral_mono (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ ξ ∈ trialBand ε t, ∀ η ∈ trialBand ε t, f ξ η ≤ g ξ η) :
    bandIntegral ε t f ≤ bandIntegral ε t g := by
  apply integral_mono_ae (band_integrable ε t hf) (band_integrable ε t hg)
  filter_upwards [ae_restrict_mem ((trialBand_measurable ε t).prod (trialBand_measurable ε t))]
    with z hz
  exact h z.1 hz.1 z.2 hz.2

theorem bandIntegral_displacement (ε : ℝ≥0) (t : ℝ) (hf : Continuous (Function.uncurry f)) :
    Integrable (fun v => ∫ ξ in frozenSupportIntersection ε t v, f ξ (ξ+v)) ∧
    bandIntegral ε t f = ∫ v, ∫ ξ in frozenSupportIntersection ε t v, f ξ (ξ+v) := by
  let A : Set (Point d) := trialBand ε t
  let G := (A ×ˢ A).indicator (Function.uncurry f)
  have hm := (trialBand_measurable (d:=d) ε t).prod (trialBand_measurable (d:=d) ε t)
  have hi : Integrable G (volume.prod volume) := (band_integrable ε t hf).integrable_indicator hm
  have hh : Integrable (fun z : Point d × Point d => G (z.1,z.1+z.2)) (volume.prod volume) :=
    (measurePreserving_prod_add volume volume).integrable_comp_of_integrable hi
  have he (v : Point d) : (∫ ξ, G (ξ,ξ+v)) =
      ∫ ξ in frozenSupportIntersection ε t v, f ξ (ξ+v) := by
    rw [← integral_indicator (measurableSet_frozenSupportIntersection ε t v)]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases h : ξ ∈ frozenSupportIntersection ε t v
    · rw [indicator_of_mem h]
      exact indicator_of_mem (show (ξ,ξ+v) ∈ A ×ˢ A from h) (Function.uncurry f)
    · rw [indicator_of_notMem h]
      exact indicator_of_notMem (show (ξ,ξ+v) ∉ A ×ˢ A from h) (Function.uncurry f)
  simp_rw [← he]
  refine ⟨hh.integral_prod_right,?_⟩
  have hs (ξ : Point d) : (∫ η, G (ξ,η)) = ∫ v, G (ξ,ξ+v) :=
    (integral_add_left_eq_self (μ:=volume) (fun η => G (ξ,η)) ξ).symm
  change (∫ z in A ×ˢ A, Function.uncurry f z ∂volume.prod volume) = _
  rw [← integral_indicator hm,integral_prod G hi]
  simp_rw [hs]
  exact integral_integral_swap hh

end HighDimensionalNeumannPolya
