module

public import HighDimensionalNeumannPolya.GridSourceBounds
public import HighDimensionalNeumannPolya.SpatialDensityEndpointBounds
public import HighDimensionalNeumannPolya.MovingMomentEstimate

/-! Positive Fourier densities for the low and high moment bounds. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)

def χ := positionIndicator C.Ω
def err := (spatialCutoffErrorSymbol C.cut).symbol
def mainSpectrum (v : Point d) := 2 * (‖𝓕 C.χ v‖^2 + ‖𝓕 C.err v‖^2)
def fullSpectrum (v : Point d) :=
  C.mainSpectrum v + ‖𝓕 C.q v‖^2 + ∑ j, ‖𝓕 (C.r j) v‖^2

theorem int_χ : Integrable C.χ := integrable_positionIndicator _ C.fin
theorem int_err : Integrable C.err :=
  (spatialCutoffCoefficientSymbols_integrable C.cut C.nonneg C.fin).1

theorem err_eq : C.err = C.p - C.χ := by
  funext x
  by_cases h : x ∈ (C.Ω : Set (Point d)) <;>
    simp [err,χ,p,spatialCutoffErrorSymbol,spatialCutoffPositionSymbol,
      spatialCutoffError,positionIndicator,h]

theorem fourier_err (v : Point d) : 𝓕 C.err v = 𝓕 C.p v - 𝓕 C.χ v := by
  rw [err_eq]
  change (∫ x, forwardPhase x v * (C.p x - C.χ x)) = _
  simp_rw [mul_sub]
  rw [integral_sub (integrable_forwardModulation C.int_p _) (integrable_forwardModulation C.int_χ _)]
  rfl

theorem main_nonneg (v : Point d) : 0 ≤ C.mainSpectrum v := by unfold mainSpectrum; positivity

theorem main_le_full (v : Point d) : C.mainSpectrum v ≤ C.fullSpectrum v :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem full_nonneg (v : Point d) : 0 ≤ C.fullSpectrum v :=
  (C.main_nonneg v).trans (C.main_le_full v)

theorem p_le_main (v : Point d) : ‖𝓕 C.p v‖^2 ≤ C.mainSpectrum v := by
  rw [mainSpectrum,fourier_err]
  have h := norm_le_norm_sub_add (𝓕 C.p v) (𝓕 C.χ v)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖𝓕 C.χ v‖ - ‖𝓕 C.p v - 𝓕 C.χ v‖)]

theorem χ_le_main (v : Point d) : ‖𝓕 C.χ v‖^2 ≤ C.mainSpectrum v := by
  unfold mainSpectrum
  linarith only [sq_nonneg ‖𝓕 C.err v‖,sq_nonneg ‖𝓕 C.χ v‖]

theorem int_χ_sq : Integrable (fun v => ‖𝓕 C.χ v‖^2) :=
  (integrable_norm_sq (𝓕 (domainIndicator C.Ω C.fin))).congr
    ((fourier_domainIndicator_positionIndicator C.Ω C.fin).fun_comp fun z => ‖z‖^2)

theorem int_main : Integrable C.mainSpectrum :=
  (C.int_χ_sq.add (integrableDensity_fourier_sq_mass (spatialCutoffErrorSymbol C.cut)
    C.int_err).1).const_mul 2

theorem int_full : Integrable C.fullSpectrum :=
  (C.int_main.add (integrableDensity_fourier_sq_mass (spatialCutoffQ0Symbol C.cut C.nonneg)
    C.int_q).1).add (integrable_finsetSum _ fun j _ =>
      (integrableDensity_fourier_sq_mass (spatialCutoffQ1Symbol C.cut C.nonneg j) (C.int_r j)).1)

end GridSource
end HighDimensionalNeumannPolya
