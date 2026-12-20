module

public import HighDimensionalNeumannPolya.SurfaceBand
public import HighDimensionalNeumannPolya.SpatialProfile

/-! The full gradient estimate is obtained by summing the coordinate
Plancherel identities before bounding the energy. -/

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

def energy (x : Point d) := ∑ i : Fin d, ‖coordinateDeriv (u Ω hf) i x‖^2

theorem coordinate_int (i : Fin d) :
    Integrable (fun x => ‖coordinateDeriv (u Ω hf) i x‖^2) ∧
      (∫ x, ‖coordinateDeriv (u Ω hf) i x‖^2) = ‖coordinateMultiplier (supp Ω hf) i‖^2 := by
  let g := coordinateMultiplier (supp Ω hf) i
  have h : (fun x => ‖(𝓕⁻ g : FreeL2 d) x‖ ^ 2) =ᵐ[volume]
      fun x => ‖coordinateDeriv (u Ω hf) i x‖^2 := by
    filter_upwards [inverseFourierCoordinate_ae_eq (supp Ω hf) i] with x hx
    rw [show (𝓕⁻ g : FreeL2 d) x = coordinateDeriv (u Ω hf) i x from hx]
  refine ⟨(integrable_norm_sq _).congr h,?_⟩
  rw [← integral_congr_ae h,integral_norm_sq,← Lp.norm_fourier_eq,fourier_fourierInv_eq]

theorem coord_sq (i : Fin d) :
    (fun ξ => ‖coordinateMultiplier (supp Ω hf) i ξ‖^2) =ᵐ[volume]
      fun ξ => ‖physicalMomentum ξ i‖^2 * ‖coeff Ω hf ξ‖^2 := by
  filter_upwards [coordinateMultiplier_coeFn (supp Ω hf) i] with ξ h
  rw [h,coordinateAmplitude,physicalMomentum_apply,norm_mul,mul_pow]
  simp only [norm_mul,Complex.norm_two,Complex.norm_real,Complex.norm_I,
    mul_one,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  norm_num

theorem energy_int : Integrable (energy Ω hf) ∧
    (∫ x, energy Ω hf x) ≤ 32 * surfaceVolume Ω hf := by
  refine ⟨integrable_finsetSum _ (fun i _ => (coordinate_int Ω hf i).1),?_⟩
  unfold energy
  rw [integral_finsetSum _ (fun i _ => (coordinate_int Ω hf i).1)]
  simp_rw [fun i => (coordinate_int Ω hf i).2,← integral_norm_sq]
  rw [← integral_finsetSum _ (fun i _ => integrable_norm_sq (coordinateMultiplier (supp Ω hf) i))]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (kinetic Ω hf)
  filter_upwards [ae_all_iff.mpr (coord_sq Ω hf)] with ξ h
  rw [PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i

def realPart (x : Point d) := (u Ω hf x).re

theorem real_smooth : ContDiff ℝ ∞ (realPart Ω hf) :=
  Complex.reCLM.contDiff.comp (u_smooth Ω hf)

theorem gradient_real_le (x : Point d) :
    ‖_root_.gradient (realPart Ω hf) x‖^2 ≤ energy Ω hf x := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  have he : _root_.gradient (realPart Ω hf) x i =
      (coordinateDeriv (u Ω hf) i x).re := by
    have hh := Complex.reCLM.hasFDerivAt.comp x
      ((u_smooth Ω hf).differentiable (by norm_num) x).hasFDerivAt
    change HasFDerivAt (realPart Ω hf) _ x at hh
    have hg := inner_gradient_left (𝕜:=ℝ) (f:=realPart Ω hf) (x:=x) (y:=EuclideanSpace.single i 1)
    simp only [EuclideanSpace.inner_single_right,conj_trivial,one_mul] at hg
    rw [hg,hh.fderiv]
    rfl
  rw [he,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end SurfaceBand
end HighDimensionalNeumannPolya
