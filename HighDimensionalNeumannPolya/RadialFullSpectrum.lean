module

public import HighDimensionalNeumannPolya.RadialDensityMass

/-! Bounds on the full spectrum use the actual norms of the derivatives
of the cutoff. The high moment allows a polynomial loss here. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)

def totalConstant (L a : ℝ) (n : ℕ) :=
  principalConstant L a n + displacementGaussianConstant a n * (L^2 + L) * sourceConstant L

theorem sourceConstant_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ sourceConstant L :=
  by unfold sourceConstant; positivity

theorem principalConstant_nonneg {L : ℝ} (hL : 0 ≤ L) (a : ℝ) (n : ℕ) :
    0 ≤ principalConstant L a n := by
  have := displacementGaussianHeatConstant_pos a n
  have := displacementGaussianConstant_pos a n
  have := sourceConstant_nonneg hL
  unfold principalConstant
  positivity

theorem totalConstant_nonneg {L : ℝ} (hL : 0 ≤ L) (a : ℝ) (n : ℕ) :
    0 ≤ totalConstant L a n := by
  have := principalConstant_nonneg hL a n
  have := displacementGaussianConstant_pos a n
  have := sourceConstant_nonneg hL
  unfold totalConstant
  positivity

variable {a : ℝ} {n : ℕ}

theorem radial_r (ha : 0 < a) (n : ℕ) :
    (∫ v, radialMoment a n v * (∑ j, ‖𝓕 (C.r j) v‖^2)) ≤
      displacementGaussianConstant a n * (C.L * (Real.sqrt d * C.price)) := by
  have hf (j : Fin d) : Integrable (fun v => ‖𝓕 (C.r j) v‖^2) :=
    (integrableDensity_fourier_sq_mass (spatialCutoffQ1Symbol C.cut C.nonneg j) (C.int_r j)).1
  have hh := displacementGaussianConstant_pos a n
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left C.r_le C.nonneg) hh.le
  refine le_trans ?_ h
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => radialMoment_integrable ha n (hf j))]
  exact Finset.sum_le_sum fun j _ =>
    radialDensity_bound ha n (spatialCutoffQ1Symbol C.cut C.nonneg j) (C.int_r j)

theorem radial_full (hd : 0 < d) (hp : 0 < volume (C.Ω : Set (Point d))) (ha : 0 < a)
    (hn : 1 ≤ n) :
    (∫ v, radialMoment a n v * C.fullSpectrum v) ≤ d * totalConstant C.L a n * C.S := by
  have hf : Integrable (fun v => ‖𝓕 C.q v‖^2) :=
    (integrableDensity_fourier_sq_mass (spatialCutoffQ0Symbol C.cut C.nonneg) C.int_q).1
  have hr : Integrable (fun v => ∑ j, ‖𝓕 (C.r j) v‖^2) := integrable_finsetSum _ fun j _ =>
    (integrableDensity_fourier_sq_mass (spatialCutoffQ1Symbol C.cut C.nonneg j) (C.int_r j)).1
  have hm := radialMoment_integrable ha n C.int_main
  have hq := radialMoment_integrable ha n hf
  have hsum : Integrable (fun v => radialMoment a n v*C.mainSpectrum v +
    radialMoment a n v*‖𝓕 C.q v‖^2) := hm.add hq
  simp_rw [fullSpectrum,mul_add]
  rw [integral_add hsum (radialMoment_integrable ha n hr),integral_add hm hq]
  have hc := displacementGaussianConstant_pos a n
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : Real.sqrt d ≤ d := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith only [h1]⟩
  have hq' := (radialDensity_bound ha n (spatialCutoffQ0Symbol C.cut C.nonneg)
    C.int_q).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left C.q_le (sq_nonneg C.L)) hc.le)
  change _ ≤ displacementGaussianConstant a n * (C.L^2 * C.price) at hq'
  have hh := add_le_add (C.radial_main hp ha hn) hq'
  have h₀ := C.price_nonneg
  have h₁ := C.S_nonneg
  have h₂ := principalConstant_nonneg C.nonneg a n
  have h₃ := C.nonneg
  refine (add_le_add (hh.trans (le_mul_of_one_le_left (by positivity) h1))
    ((C.radial_r ha n).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h₀) h₃) hc.le))).trans_eq ?_
  unfold totalConstant price
  ring

end GridSource
end HighDimensionalNeumannPolya
