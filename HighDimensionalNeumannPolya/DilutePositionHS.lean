module

public import HighDimensionalNeumannPolya.DiluteKernelPointwise
public import HighDimensionalNeumannPolya.SpatialDensitySandwichBounds

/-! The two linear terms and the squared displacement term have
the same integrable majorant. -/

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
variable (D)

def bound : ℝ≥0∞ :=
  ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (envelope (coeff hf hL) (factor D) ξ η)

theorem bound_of_kernel {K : Point d → Point d → ℂ} (hD : 1 ≤ D)
    (h₁ : ∀ ξ η, ξ ∉ diluteBand d D → K ξ η = 0)
    (h₂ : ∀ ξ η, η ∉ diluteBand d D → K ξ η = 0)
    (h₃ : ∀ ξ η, ξ ∈ diluteBand d D → η ∈ diluteBand d D →
      ‖K ξ η‖^2 ≤ poly (ξ-η) * (factor D * spectrum hf hL (ξ-η))) :
    (∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (‖K ξ η‖^2)) ≤ bound D hf hL :=
  lintegral_mono fun ξ => lintegral_mono fun η => ENNReal.ofReal_le_ofReal
    (kernel_le hf hL hD h₁ h₂ h₃ ξ η)

theorem position_real (x : Point d) :
    (starRingEnd ℂ) ((spatialCutoffPositionSymbol hf).symbol x) =
      (spatialCutoffPositionSymbol hf).symbol x := by
  by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [spatialCutoffPositionSymbol,h]

theorem position_le (v : Point d) :
    ‖𝓕 (spatialCutoffPositionSymbol hf).symbol v‖^2 ≤ spectrum hf hL v := by
  rw [spectrum_eq]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem linear_pointwise (hD : 1 ≤ D) {z v : Point d} (hz : z ∈ diluteBand d D) :
    ‖(edge d D).symbol z‖^2 * ‖𝓕 (spatialCutoffPositionSymbol hf).symbol v‖^2 ≤
      poly v * (factor D * spectrum hf hL v) := by
  have hx := mem_diluteBand.mp hz
  have hp := (zero_le_one.trans hD).trans hx.1.le
  rw [edge_in (zero_le_one.trans hD) hz,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ hp hx.2 2) (position_le hf hL v)
    (sq_nonneg _) (sq_nonneg _)) ?_
  have hn : 0 ≤ spectrum hf hL v := densitySpectrum_nonneg _ _
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)) hn).trans
    (le_mul_of_one_le_left (mul_nonneg (factor_pos _).le hn) (poly_ge _))

theorem left_le (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 1 ≤ D) :
    hilbertSchmidtSq (leftTerm D hf) ≤ bound D hf hL := by
  rw [leftTerm,spatialCutoffPositionOperator,(integrableDensity_sandwich_kernel_and_hilbertSchmidtSq
    _ _ _ (spatialCutoffPositionSymbol_integrable hf hfin) (position_real hf)).2]
  apply bound_of_kernel D hf hL hD
  · intro ξ η h
    simp [edge_out h]
  · intro ξ η h
    simp [mask_out h]
  intro ξ η hx hy
  rw [mask_in hy,mul_one,norm_mul,mul_pow]
  exact linear_pointwise D hf hL hD hx

theorem right_le (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 1 ≤ D) :
    hilbertSchmidtSq (rightTerm D hf) ≤ bound D hf hL := by
  rw [rightTerm,spatialCutoffPositionOperator,(integrableDensity_sandwich_kernel_and_hilbertSchmidtSq
    _ _ _ (spatialCutoffPositionSymbol_integrable hf hfin) (position_real hf)).2]
  apply bound_of_kernel D hf hL hD
  · intro ξ η h
    simp [mask_out h]
  · intro ξ η h
    simp [edge_out h]
  intro ξ η hx hy
  rw [mask_in hx,one_mul,mul_comm,norm_mul,mul_pow]
  exact linear_pointwise D hf hL hD hy

end Dilute
end HighDimensionalNeumannPolya
