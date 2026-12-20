module

public import HighDimensionalNeumannPolya.PowerRowIntegral

/-! Integration of the full-space difference kernel and identification
with the Hilbert--Schmidt commutator power. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def commMass (b : Point d → ℂ) (f : Point d → ℝ) :=
  ∫ z, Function.uncurry (commRow b f) z ∂volume.prod volume

variable {f : Point d → ℝ} {b : Point d → ℂ}

theorem commRow_integrable_bound (b : BoundedSymbol (Point d)) (hb : Integrable b.symbol)
    (hr : ∀ x, (starRingEnd ℂ) (b.symbol x) = b.symbol x)
    (hc : Continuous f) (hf : Integrable (fun ξ => f ξ^2)) :
    Integrable (Function.uncurry (commRow b.symbol f)) (volume.prod volume) ∧
    commMass b.symbol f ≤ 4 * (∫ ξ, f ξ^2) * ∫ x, ‖b.symbol x‖^2 := by
  let R := Function.uncurry (powerRow b.symbol f)
  have hi : Integrable R (volume.prod volume) :=
    powerRow_integrable (integrableDensity_fourier_sq_mass b hb).1 hf
  have hs : Integrable (fun z => R z.swap) (volume.prod volume) := hi.swap
  have hh : Integrable (fun z => 2*(R z + R z.swap)) (volume.prod volume) :=
    (hi.add hs).const_mul 2
  have hu : Integrable (Function.uncurry (commRow b.symbol f)) (volume.prod volume) := by
    refine hh.mono' (commRow_continuous hb hc).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (commRow_nonneg _ _ _ _)]
    exact commRow_le b hr f _ _
  refine ⟨hu,(integral_mono hu hh fun z => commRow_le b hr f z.1 z.2).trans_eq ?_⟩
  rw [integral_const_mul,integral_add hi hs,integral_prod_swap R]
  have he : (∫ z, R z ∂volume.prod volume) =
      (∫ ξ, f ξ^2) * ∫ x, ‖b.symbol x‖^2 := powerRow_integral b hb hf
  rw [he]
  ring

theorem commPower_eq (hb : Integrable b) (hc : Continuous f)
    (hi : Integrable (Function.uncurry (commRow b f)) (volume.prod volume)) :
    commPower b f = ENNReal.ofReal (commMass b f) := by
  unfold commMass
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z => commRow_nonneg _ _ z.1 z.2)]
  rw [lintegral_prod _ ((commRow_continuous hb hc).measurable.ennreal_ofReal.aemeasurable)]
  rfl

theorem bandIntegral_le_commMass (ε : ℝ≥0) (t : ℝ)
    (hi : Integrable (Function.uncurry (commRow b f)) (volume.prod volume)) :
    bandIntegral ε t (commRow b f) ≤ commMass b f :=
  setIntegral_le_integral hi (Filter.Eventually.of_forall fun z => commRow_nonneg _ _ z.1 z.2)

end HighDimensionalNeumannPolya
