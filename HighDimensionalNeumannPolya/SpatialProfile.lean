module

public import HighDimensionalNeumannPolya.IntervalStep
public import HighDimensionalNeumannPolya.SmoothCutoffDerivatives
public import HighDimensionalNeumannPolya.CutoffDisjoint

/-! Smooth cutoff functions of a uniformly Lipschitz density.
All derivative bounds refer to the full Euclidean gradient. -/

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
open scoped ContDiff
open FrozenTrial
variable {C : ℝ≥0} {a b τ : ℝ} {Ω : Opens (Point d)}

structure SpatialProfile (d : ℕ) (C : ℝ≥0) where
  val : Point d → ℝ
  smooth : ContDiff ℝ ∞ val
  lip : LipschitzWith C val

theorem intervalStep_lipschitz (a b : ℝ) :
    LipschitzWith (⟨transitionDerivativeBound,transitionDerivativeBound_pos.le⟩ * ‖(b-a)⁻¹‖₊)
      (intervalStep a b) := by
  apply smoothTransition_lipschitz.comp (g:=fun x => (x-a)/(b-a))
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq,Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,div_eq_mul_inv,
    abs_mul,coe_nnNorm,Real.norm_eq_abs,mul_comm]

theorem gradient_zero_on_lower_plateau {f : Point d → ℝ}
    (hf : ∀ x, 0 ≤ f x) {x : Point d} (hx : f x = 0) :
    _root_.gradient f x = 0 := by
  have hm : IsLocalMin f x := Eventually.of_forall fun y => by rw [hx]; exact hf y
  rw [_root_.gradient,hm.fderiv_eq_zero,map_zero]

namespace SpatialProfile
variable (γ : SpatialProfile d C)

def above (Ω : Opens (Point d)) (a : ℝ) : Opens (Point d) :=
  ⟨(Ω : Set (Point d)) ∩ {x | a < γ.val x},
    Ω.isOpen.inter (isOpen_lt continuous_const γ.smooth.continuous)⟩

theorem above_le (a : ℝ) : γ.above Ω a ≤ Ω := inter_subset_left

theorem above_fin (h : volume (Ω : Set (Point d)) < (∞:ℝ≥0∞)) (a : ℝ) :
    volume (γ.above Ω a : Set (Point d)) < (∞:ℝ≥0∞) :=
  (measure_mono (γ.above_le a)).trans_lt h

theorem above_mono (hab : a ≤ b) : γ.above Ω b ≤ γ.above Ω a :=
  fun _ hx => ⟨hx.1,hab.trans_lt hx.2⟩

def cut (a b : ℝ) := intervalStep a b ∘ γ.val
def reverseCut (a b : ℝ) (x : Point d) := 1 - γ.cut a b x

def price (C : ℝ≥0) (a b : ℝ) : ℝ≥0 :=
  ⟨transitionDerivativeBound,transitionDerivativeBound_pos.le⟩ * ‖(b-a)⁻¹‖₊ * C

theorem cut_grad (a b : ℝ) (x : Point d) :
    ‖_root_.gradient (γ.cut a b) x‖ ≤ price C a b := by
  rw [norm_gradient_eq_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ ((intervalStep_lipschitz a b).comp γ.lip)

theorem reverse_grad (a b : ℝ) (x : Point d) :
    ‖_root_.gradient (γ.reverseCut a b) x‖ ≤ price C a b := by
  rw [norm_gradient_eq_fderiv]
  apply norm_fderiv_le_of_lipschitz ℝ
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [reverseCut,reverseCut,dist_sub_left]
  exact ((intervalStep_lipschitz a b).comp γ.lip).dist_le_mul x y

theorem cut_zero (hab : a < b) {x : Point d} (hx : γ.val x ≤ a) :
    γ.cut a b x = 0 ∧ _root_.gradient (γ.cut a b) x = 0 := by
  have h : γ.cut a b x = 0 := intervalStep_zero hab hx
  exact ⟨h,gradient_zero_on_lower_plateau (fun _ => (intervalStep_mem _ _ _).1) h⟩

theorem reverse_zero (hab : a < b) {x : Point d} (hx : b ≤ γ.val x) :
    γ.reverseCut a b x = 0 ∧ _root_.gradient (γ.reverseCut a b) x = 0 := by
  have h : γ.reverseCut a b x = 0 := sub_eq_zero.mpr (intervalStep_one hab hx).symm
  exact ⟨h,gradient_zero_on_lower_plateau
    (fun _ => sub_nonneg.mpr (intervalStep_mem _ _ _).2) h⟩

theorem separated (hτ : 0 < τ) :
    SeparatedCutoffs (γ.reverseCut (τ/2) τ) (γ.cut (2*τ) (3*τ)) := by
  intro x
  rcases le_total τ (γ.val x) with h|h
  · exact Or.inl (γ.reverse_zero (by linarith) h)
  exact Or.inr (γ.cut_zero (by linarith) (by linarith))

end SpatialProfile
end HighDimensionalNeumannPolya
