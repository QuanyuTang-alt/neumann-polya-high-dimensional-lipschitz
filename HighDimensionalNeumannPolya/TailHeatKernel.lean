module

public import HighDimensionalNeumannPolya.HilbertRows
public import HighDimensionalNeumannPolya.TailHeatShift
public import HighDimensionalNeumannPolya.SpatialDensitySandwichBounds

/-! The exact kernel of the heat approximation error. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailHeat
variable {b : ℝ≥0} (hb : 0 < (b:ℝ))
    (hf : volume (Ω : Set (Point d)) < ∞)

def heat (Ω : Opens (Point d)) (b : ℝ≥0) := fourierConjugateSymbol (heatPositionSymbol Ω b)

def diff (Ω : Opens (Point d)) :=
  sharpK d * (positionProjection Ω * (symbol d hb).operator volume - heat Ω b)

def kernel (Ω : Opens (Point d)) (b : ℝ≥0) (ξ η : Point d) :=
  (sharpRootSymbol d).symbol ξ *
    (((Y b (-shellX d 0 η) - heatSymbol b (ξ-η) : ℝ) : ℂ) * positionKernel Ω ξ η)

theorem kernel_sq (ξ η : Point d) :
    ‖kernel Ω b ξ η‖ ^ 2 = error b ξ η * ‖positionKernel Ω ξ η‖ ^ 2 := by
  rw [kernel,norm_mul,norm_mul,mul_pow,mul_pow,SharpPlane.root_sq,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,error,mul_assoc]

include hf in
theorem diff_rows : HasHilbertRows (diff hb Ω) (kernel Ω b) := by
  have ha := HasHilbertRows.position hf
  have hv := ha.right (symbol d hb)
  have hu := HasHilbertRows.spatial (heatPositionSymbol Ω b)
    (integrable_heatPositionIndicator Ω hf b) (memLp_heatPositionIndicator Ω hf b)
    (conj_heatPositionIndicator Ω b)
  apply ((hv.sub hu).left (sharpRootSymbol d)).congr
  intro ξ η
  change (sharpRootSymbol d).symbol ξ * (positionKernel Ω ξ η * (Y b (-shellX d 0 η) : ℂ) -
    𝓕 (heatPositionIndicator Ω b) (ξ-η)) = _
  rw [fourier_heatPositionIndicator Ω hf,kernel,Complex.ofReal_sub,sub_mul,positionKernel]
  ring

theorem root_mem (d : ℕ) : MemLp (sharpRootSymbol d).symbol 2 volume :=
  (memLp_two_iff_integrable_sq_norm (sharpRootSymbol d).measurable.aestronglyMeasurable).mpr
    (shellProfileSymbol_norm_sq_integrable _ _ _)

include hf in
theorem diff_hs : IsHilbertSchmidt (diff hb Ω) := by
  have ha := fourierDensity_leftLocalized_estimate (heatPositionSymbol Ω b) (sharpRootSymbol d)
    (memLp_heatPositionIndicator Ω hf b) (root_mem d) (conj_heatPositionIndicator Ω b)
  rw [diff,mul_sub,← mul_assoc]
  exact ((sharpK_positionProjection_hs Ω hf).comp_right _).sub ha.1

include hf in
theorem diff_sq (hp : 0 < volume (Ω : Set (Point d))) :
    hilbertSchmidtNorm (diff hb Ω) ^ 2 = domainVolume (Ω : Set (Point d)) *
      (∫ v, (∫ ξ, error b ξ (ξ+v)) ∂indicatorSpectrum Ω hf) := by
  obtain ⟨hi,he⟩ := (diff_rows hb hf).sq (diff_hs hb hf)
  simp_rw [kernel_sq] at hi he
  exact he.trans (integral_positionKernel_sq_weight Ω hf hp (error b) hi)

end TailHeat
end HighDimensionalNeumannPolya
