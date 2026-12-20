module

public import HighDimensionalNeumannPolya.SharpPlane
public import HighDimensionalNeumannPolya.TailGram
public import HighDimensionalNeumannPolya.DiluteLevel

/-! The normalized local density of low modes. Its smoothness follows
by subtracting a finite sum from the full, constant diagonal. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
namespace NormalizedDomain
variable (X : NormalizedDomain) {q : ℝ} (hq : 0 < q)
open scoped ContDiff FourierTransform
open SharpPlane

def gamma (y : Point X.d) := ‖X.F hq (plane y)‖ ^ 2 / unitWeyl X.d

theorem gamma_nonneg (y : Point X.d) : 0 ≤ X.gamma hq y :=
  div_nonneg (sq_nonneg _) (unitWeyl_pos X.dim_pos).le

theorem gamma_le (hd : 4 ≤ X.d) (y : Point X.d) : X.gamma hq y ≤ scale :=
  (div_le_iff₀ (unitWeyl_pos X.dim_pos)).mpr
    ((pow_le_pow_left₀ (norm_nonneg _) (X.modes.low_norm_le _ _ _) 2).trans (plane_le hd y))

theorem gamma_smooth : ContDiff ℝ ∞ (X.gamma hq) := by
  have hi (f : FreeL2 X.d) : ContDiff ℝ ∞ (fun y => ‖⟪f,plane y⟫_ℂ‖ ^ 2) := by
    simp_rw [norm_inner_symm f,SharpPlane.eval]
    exact (contDiff_inverseFourier (support f)).norm_sq ℝ
  unfold gamma F
  simp_rw [TraceEigenbasis.low_norm_sq,plane_sq]
  exact (contDiff_const.sub (ContDiff.sum fun i _ => hi (X.modes.b i))).div_const _

def gammaBound : ℝ≥0 := ⟨2 * scale,mul_nonneg (by norm_num) scale_pos.le⟩

theorem gamma_lip (hd : 4 ≤ X.d) : LipschitzWith gammaBound (X.gamma hq) := by
  have hw := unitWeyl_pos X.dim_pos
  let M := scale * unitWeyl X.d
  have hm : 0 ≤ M := (mul_pos scale_pos hw).le
  have hn (v : FreeL2 X.d) : ‖X.F hq v‖ ≤ ‖v‖ := X.modes.low_norm_le _ _ _
  have hl (y : Point X.d) : ‖X.F hq (plane y)‖ ≤ Real.sqrt M :=
    (hn _).trans (Real.le_sqrt_of_sq_le (plane_le hd y))
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hs : ‖X.F hq (plane y) - X.F hq (plane z)‖ ≤ Real.sqrt M * ‖y-z‖ := by
    rw [← map_sub]
    refine (hn _).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow,Real.sq_sqrt hm]
    exact plane_diff hd y z
  rw [Real.dist_eq,dist_eq_norm_sub,gamma,gamma,← sub_div,abs_div,
    abs_of_pos hw,div_le_iff₀ hw, sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm (_+_) |_|]
  refine (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hs)
    (add_le_add (hl y) (hl z)) (by positivity) (by positivity)).trans_eq ?_
  change _ = 2*scale * ‖y-z‖ * unitWeyl X.d
  rw [show Real.sqrt M * ‖y-z‖ * (Real.sqrt M + Real.sqrt M) =
    2 * Real.sqrt M ^ 2 * ‖y-z‖ by ring,Real.sq_sqrt hm]
  unfold M
  ring

def density (hd : 4 ≤ X.d) : SpatialProfile X.d gammaBound :=
  ⟨X.gamma hq,X.gamma_smooth hq,X.gamma_lip hq hd⟩

end NormalizedDomain
end HighDimensionalNeumannPolya
