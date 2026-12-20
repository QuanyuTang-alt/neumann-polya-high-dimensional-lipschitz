module

public import HighDimensionalNeumannPolya.BandAxisMass
public import HighDimensionalNeumannPolya.TrialCommPower

/-! Whole-space kernel identities in ordinary integrals. The row
formula below uses Plancherel in the spatial variable only. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def powerRow (b : Point d → ℂ) (f : Point d → ℝ) (ξ η : Point d) :=
  f ξ ^ 2 * powerKernel b ξ η

def commRow (b : Point d → ℂ) (f : Point d → ℝ) (ξ η : Point d) :=
  (f ξ - f η)^2 * powerKernel b ξ η

variable {b : Point d → ℂ} {f : Point d → ℝ}

theorem powerRow_continuous (hb : Integrable b) (hf : Continuous f) :
    Continuous (Function.uncurry (powerRow b f)) :=
  ((hf.comp continuous_fst).pow 2).mul (powerKernel_continuous hb)

theorem commRow_continuous (hb : Integrable b) (hf : Continuous f) :
    Continuous (Function.uncurry (commRow b f)) :=
  (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2).mul
    (powerKernel_continuous hb)

theorem powerRow_nonneg (b : Point d → ℂ) (f : Point d → ℝ) (ξ η : Point d) :
    0 ≤ powerRow b f ξ η := mul_nonneg (sq_nonneg _) (sq_nonneg _)
theorem commRow_nonneg (b : Point d → ℂ) (f : Point d → ℝ) (ξ η : Point d) :
    0 ≤ commRow b f ξ η := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem powerRow_integrable (hb : Integrable (fun ξ => ‖𝓕 b ξ‖^2))
    (hf : Integrable (fun ξ => f ξ^2)) :
    Integrable (Function.uncurry (powerRow b f)) (volume.prod volume) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure (Point d))).integrable_comp_of_integrable hb
  have h := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hf.mul_prod hn)
  simpa only [Function.comp_def,neg_sub,powerRow,powerKernel,Function.uncurry] using! h

theorem powerRow_integral (b : BoundedSymbol (Point d)) (hb : Integrable b.symbol)
    (hf : Integrable (fun ξ => f ξ^2)) :
    (∫ z, powerRow b.symbol f z.1 z.2 ∂volume.prod volume) =
      (∫ ξ, f ξ^2) * ∫ x, ‖b.symbol x‖^2 := by
  obtain ⟨hi,he⟩ := integrableDensity_fourier_sq_mass b hb
  rw [integral_prod (fun z : Point d × Point d => powerRow b.symbol f z.1 z.2) (powerRow_integrable hi hf),← he]
  have ht (ξ : Point d) : (∫ η, ‖𝓕 b.symbol (ξ-η)‖^2) = ∫ η, ‖𝓕 b.symbol η‖^2 :=
    integral_sub_left_eq_self (μ:=volume) (fun η => ‖𝓕 b.symbol η‖^2) ξ
  simp only [powerRow,powerKernel,integral_const_mul,ht,
    integral_mul_const]

theorem commRow_le (b : BoundedSymbol (Point d))
    (hr : ∀ x, (starRingEnd ℂ) (b.symbol x) = b.symbol x) (f : Point d → ℝ) (ξ η : Point d) :
    commRow b.symbol f ξ η ≤
      2*(powerRow b.symbol f ξ η + powerRow b.symbol f η ξ) := by
  rw [commRow,powerRow,powerRow,powerKernel_symm b hr η ξ,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (f ξ+f η)]) (sq_nonneg _)

end HighDimensionalNeumannPolya
