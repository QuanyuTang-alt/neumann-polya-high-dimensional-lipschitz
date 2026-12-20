module

public import HighDimensionalNeumannPolya.DiluteRadial

/-! The four scalar integrals for the trace of the band restriction. -/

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

def spaceMass (Ω : Opens (Point d)) (f : Point d → ℝ) :=
  ∫ x in (Ω : Set (Point d)), f x ^ 2

def derivativeMass (Ω : Opens (Point d)) (f : Point d → ℝ) :=
  ∫ x in (Ω : Set (Point d)), ‖_root_.gradient f x‖ ^ 2

def freeMass (d : ℕ) (D : ℝ) := ∫ ξ in diluteBand d D, shellX d 0 ξ

theorem position_mass :
    ∫ x, (spatialCutoffPositionSymbol hf).symbol x = (spaceMass Ω f : ℂ) := by
  simp only [spatialCutoffPositionSymbol,integral_indicator Ω.isOpen.measurableSet,
    integral_complex_ofReal,spaceMass]

theorem derivative_mass :
    ∫ x, (spatialCutoffQ0Symbol hf hL).symbol x = (derivativeMass Ω f : ℂ) := by
  simp only [spatialCutoffQ0Symbol,integral_complex_ofReal,spatialCutoffQ0,
    integral_indicator Ω.isOpen.measurableSet,derivativeMass]

theorem mask_mass (d : ℕ) (D : ℝ) :
    ∫ ξ, (mask d D).symbol ξ * (mask d D).symbol ξ =
      (volume.real (diluteBand d D) : ℂ) := by
  have he (ξ : Point d) : (mask d D).symbol ξ * (mask d D).symbol ξ =
      (diluteBand d D).indicator (fun _ => (1:ℂ)) ξ := by
    by_cases h : ξ ∈ diluteBand d D <;> simp [mask,h]
  simp only [he,integral_indicator (measurableSet_diluteBand d D),
    setIntegral_const,Complex.real_smul,mul_one]

theorem edge_mass (d : ℕ) (hD : 0 ≤ D) :
    ∫ ξ, (edge d D).symbol ξ * (mask d D).symbol ξ = (freeMass d D : ℂ) := by
  have he (ξ : Point d) : (edge d D).symbol ξ * (mask d D).symbol ξ =
      (diluteBand d D).indicator (fun ξ => (shellX d 0 ξ:ℂ)) ξ := by
    by_cases h : ξ ∈ diluteBand d D
    · simp [mask_in h,edge_in hD h,h]
    · simp [mask_out h,h]
  simp only [he,integral_indicator (measurableSet_diluteBand d D),
    integral_complex_ofReal,freeMass]

theorem freeMass_lower (d : ℕ) (hD : 0 ≤ D) :
    volume.real (diluteBand d D) * D ≤ freeMass d D := by
  have hi : IntegrableOn (shellX d 0) (diluteBand d D) :=
    ((continuous_shellX d 0).continuousOn.integrableOn_compact
      (trialBand_compact 0 0)).mono_set (sdiff_subset.trans (innerBall_subset hD))
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (diluteBand_finite hD).ne) hi
    (measurableSet_diluteBand _ _) (fun _ hx => (mem_diluteBand.mp hx).1.le)

end Dilute
end HighDimensionalNeumannPolya
