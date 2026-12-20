module

public import HighDimensionalNeumannPolya.SurfaceCosts
public import HighDimensionalNeumannPolya.SpatialDensityEndpointBounds
public import HighDimensionalNeumannPolya.SpatialCutoffSmoothTrial

/-! Fourier differentiation of the smooth cutoff. Its full momentum
energy is controlled by the geometric heat deficit. -/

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

theorem symbol_smooth : ContDiff ℝ ∞ (symbol Ω hf).symbol :=
  Complex.ofRealCLM.contDiff.comp (smooth Ω hf)

theorem symbol_derivative_int : Integrable (fderiv ℝ (symbol Ω hf).symbol) := by
  refine ((grad_cost Ω hf).1.norm.const_mul ‖Complex.ofRealCLM‖).mono'
    ((symbol_smooth Ω hf).continuous_fderiv (by norm_num)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have h := Complex.ofRealCLM.hasFDerivAt.comp x
    ((smooth Ω hf).differentiable (by norm_num) x).hasFDerivAt
  change HasFDerivAt (symbol Ω hf).symbol _ x at h
  change _ ≤ ‖Complex.ofRealCLM‖ * ‖_root_.gradient (step Ω hf) x‖
  rw [h.fderiv,norm_gradient_eq_fderiv]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem fourier_grad (i : Fin d) (v : Point d) :
    𝓕 ((grad Ω hf).component i).symbol v =
      Complex.I * (physicalMomentum v i : ℂ) * 𝓕 (symbol Ω hf).symbol v := by
  let e := EuclideanSpace.single i (1:ℝ)
  have he : (fun x => fderiv ℝ (symbol Ω hf).symbol x e) = ((grad Ω hf).component i).symbol :=
    funext fun x => coordinateDeriv_realCutoff ((smooth Ω hf).of_le (by norm_num)) i x
  have hi := symbol_derivative_int Ω hf
  have hh : 𝓕 (fderiv ℝ (symbol Ω hf).symbol) v e =
      𝓕 (fun x => fderiv ℝ (symbol Ω hf).symbol x e) v :=
    Real.fourierIntegral_continuousLinearMap_apply' (L:=innerSL ℝ) hi
  rw [← he,← hh,Real.fourier_fderiv (symbol_int Ω hf)
    ((symbol_smooth Ω hf).differentiable (by norm_num)) hi,
    VectorFourier.fourierSMulRight_apply,neg_apply]
  have hv : innerSL ℝ v e = v i := by
    change ⟪v,EuclideanSpace.single i 1⟫_ℝ = v i
    simp [EuclideanSpace.inner_single_right]
  rw [neg_apply,hv,physicalMomentum_apply,Complex.real_smul,smul_eq_mul]
  push_cast
  ring

theorem energy_eq (v : Point d) :
    ‖physicalMomentum v‖ ^ 2 * ‖𝓕 (symbol Ω hf).symbol v‖ ^ 2 =
      ∑ i, ‖𝓕 ((grad Ω hf).component i).symbol v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Finset.sum_mul,fourier_grad,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,mul_pow]

theorem momentum_energy :
    Integrable (fun v => ‖physicalMomentum v‖ ^ 2 * ‖𝓕 (symbol Ω hf).symbol v‖ ^ 2) ∧
      (∫ v, ‖physicalMomentum v‖ ^ 2 * ‖𝓕 (symbol Ω hf).symbol v‖ ^ 2) ≤
        cost * surfaceVolume Ω hf := by
  have hi (i : Fin d) := integrableDensity_fourier_sq_mass ((grad Ω hf).component i)
    ((grad Ω hf).component_integrable (grad_cost Ω hf).1 i)
  simp_rw [energy_eq]
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  simp_rw [fun i => (hi i).2]
  have hj (i : Fin d) : Integrable (fun x => ‖((grad Ω hf).component i).symbol x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (BoundedSymbol.measurable _).aestronglyMeasurable).mp
      (integrableBoundedSymbol_memLp _ ((grad Ω hf).component_integrable (grad_cost Ω hf).1 i))
  rw [← integral_finsetSum _ (fun i _ => hj i)]
  simpa only [BoundedVectorDensity.component,Complex.norm_real,PiLp.norm_sq_eq_of_L2] using
    (grad_energy Ω hf).2

end SurfaceBand
end HighDimensionalNeumannPolya
