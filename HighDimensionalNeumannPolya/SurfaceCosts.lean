module

public import HighDimensionalNeumannPolya.SurfaceStep
public import HighDimensionalNeumannPolya.BoundedVectorDensity
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-! The smoothed spatial cutoff and its gradient have dimension-free
integral estimates even though their pointwise derivative bound may
depend on the domain. -/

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
open scoped ContDiff FourierTransform
namespace SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < (∞:ℝ≥0∞))

def cost := 32*(C:ℝ)^2 + 512

theorem cost_pos : 0 < cost := by unfold cost; positivity

def symbol : BoundedSymbol (Point d) where
  symbol x := step Ω hf x
  measurable := Complex.continuous_ofReal.measurable.comp (smooth Ω hf).continuous.measurable
  bound := 1
  norm_le x := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mem Ω hf x).1]
    exact (mem Ω hf x).2

def changeSymbol := boundedSymbolSub (symbol Ω hf) (positionSymbol Ω)

theorem change_cost : Integrable (changeSymbol Ω hf).symbol ∧
    (∫ x, ‖(changeSymbol Ω hf).symbol x‖) ≤ 512 * surfaceVolume Ω hf := by
  have hi := (err_int Ω hf).1.const_mul 16
  have hn : Integrable (changeSymbol Ω hf).symbol := hi.mono'
    (changeSymbol Ω hf).measurable.aestronglyMeasurable (Eventually.of_forall (distance Ω hf))
  refine ⟨hn,(integral_mono hn.norm hi (distance Ω hf)).trans ?_⟩
  rw [integral_const_mul]
  linarith only [(err_int Ω hf).2]

theorem symbol_int : Integrable (symbol Ω hf).symbol := by
  have he : (symbol Ω hf).symbol = (changeSymbol Ω hf).symbol + positionIndicator Ω := by
    ext1 x
    exact (sub_add_cancel _ _).symm
  rw [he]
  exact (change_cost Ω hf).1.add (integrable_positionIndicator Ω hf)

theorem grad_max (x : Point d) : ‖_root_.gradient (step Ω hf) x‖ ≤
    C * (‖Complex.reCLM‖ * inverseFourierDerivativeBound (coeff Ω hf)) := by
  refine (grad_le Ω hf x).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  have he := Complex.reCLM.hasFDerivAt.comp x
    ((u_smooth Ω hf).differentiable (by norm_num) x).hasFDerivAt
  change HasFDerivAt (realPart Ω hf) _ x at he
  rw [norm_gradient_eq_fderiv,he.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_inverseFourier_le (supp Ω hf) x) (norm_nonneg _))

def grad : BoundedVectorDensity d where
  value := _root_.gradient (step Ω hf)
  measurable := (continuous_gradient_of_contDiff (smooth Ω hf)).measurable
  bound := ⟨_,(norm_nonneg _).trans (grad_max Ω hf 0)⟩
  norm_le := grad_max Ω hf

theorem grad_cost : Integrable (grad Ω hf).value ∧
    (∫ x, ‖(grad Ω hf).value x‖) ≤ cost * surfaceVolume Ω hf := by
  have hi := (energy_int Ω hf).1.const_mul ((C:ℝ)^2)
  have hj := (err_int Ω hf).1.const_mul 16
  have hm := hi.add hj
  have hn : Integrable (grad Ω hf).value :=
    hm.mono' (grad Ω hf).measurable.aestronglyMeasurable (Eventually.of_forall (grad_one Ω hf))
  refine ⟨hn,(integral_mono hn.norm hm (grad_one Ω hf)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,cost]
  nlinarith only [(err_int Ω hf).2,mul_le_mul_of_nonneg_left (energy_int Ω hf).2 (sq_nonneg (C:ℝ))]

theorem grad_energy : Integrable (fun x => ‖(grad Ω hf).value x‖^2) ∧
    (∫ x, ‖(grad Ω hf).value x‖^2) ≤ cost * surfaceVolume Ω hf := by
  have hi := (energy_int Ω hf).1.const_mul ((C:ℝ)^2)
  have hn : Integrable (fun x => ‖(grad Ω hf).value x‖^2) := by
    refine hi.mono' ((grad Ω hf).measurable.norm.pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact grad_sq Ω hf x
  refine ⟨hn,(integral_mono hn hi (grad_sq Ω hf)).trans ?_⟩
  rw [integral_const_mul,cost]
  nlinarith only [surfaceVolume_nonneg Ω hf,
    mul_le_mul_of_nonneg_left (energy_int Ω hf).2 (sq_nonneg (C:ℝ))]

end SurfaceBand
end HighDimensionalNeumannPolya
