module

public import HighDimensionalNeumannPolya.SharpOperators
public import HighDimensionalNeumannPolya.ShellDirection
public import HighDimensionalNeumannPolya.TrialBand
public import HighDimensionalNeumannPolya.SourceDirectionalMoments

/-! Uniform radial and directional moments for the sharp root. -/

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
namespace SharpPlane

def scale := 4 * polynomialExpConstant 3

theorem scale_pos : 0 < scale := mul_pos (by norm_num) (polynomialExpConstant_pos _)

theorem root_sq (ξ : Point d) :
    ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 = positiveShell d 0 ξ := by
  simp only [sharpRootSymbol,shellProfileSymbol,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt',positiveShell]

theorem major {k : ℕ} (hk : 0 < k) (hk' : k ≤ 3) (ξ : Point d) :
    positiveShell d 0 ξ ^ k ≤ positiveShellProfile 0 3 (shellX d 0 ξ) := by
  unfold positiveShell positiveShellProfile
  by_cases h : 0 < shellX d 0 ξ
  · rw [indicator_of_mem h,max_eq_left h.le,sub_zero]
    exact (pow_le_pow_left₀ h.le (le_add_of_nonneg_left zero_le_one) k).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right h.le) hk')
  rw [indicator_of_notMem h,max_eq_right (le_of_not_gt h),zero_pow hk.ne']

theorem mass (hd : 4 ≤ d) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 3) :
    (∫ ξ : Point d, positiveShell d 0 ξ ^ k) ≤ scale * unitWeyl d := by
  have hi : Integrable (fun ξ => positiveShell d 0 ξ ^ k) := ((continuous_positiveShell d 0).pow k).integrable_of_hasCompactSupport
    ((hasCompactSupport_positiveShell d 0).comp_left (g:=fun y : ℝ => y^k) (zero_pow hk.ne'))
  refine (integral_mono hi (integrable_positiveShellProfile (t:=0) le_rfl 3)
    (major hk hk')).trans ?_
  apply (div_le_iff₀ (unitWeyl_pos (d:=d) (by omega))).mp
  simpa only [neg_zero,zero_div,Real.exp_zero,mul_one,scale,unitWeyl,positiveShellProfile] using!
    normalized_shellTailMoment_le hd (t:=0) le_rfl (s:=0) le_rfl 3

theorem direction (hd : 4 ≤ d) (v : Point d) :
    Integrable (fun ξ : Point d => ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 *
      |⟪physicalMomentum ξ,v⟫_ℝ| ^ 2) ∧
    (∫ ξ : Point d, ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 *
      |⟪physicalMomentum ξ,v⟫_ℝ| ^ 2) ≤ scale * unitWeyl d * ‖v‖ ^ 2 := by
  have hw := unitWeyl_pos (d:=d) (by omega)
  apply directional_square_unit_to_all _ (mul_pos scale_pos hw).le _ v
  intro e he
  have hi := integrable_shell_directionalProfile (s:=0) (t:=0) le_rfl 3 e he
  have hb (ξ : Point d) : ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 *
      |⟪physicalMomentum ξ,e⟫_ℝ| ^ 2 ≤
      ⟪physicalMomentum ξ,e⟫_ℝ ^ 2 * positiveShellProfile 0 3 (shellX d 0 ξ) := by
    rw [root_sq,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using major (k:=1) (by decide) (by decide) ξ)
      (sq_nonneg _)
  have hm : Integrable (fun ξ : Point d => ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 *
      |⟪physicalMomentum ξ,e⟫_ℝ| ^ 2) := by
    apply hi.mono'
    · simp_rw [root_sq]
      exact ((continuous_positiveShell d 0).mul
        (by unfold physicalMomentum; fun_prop)).aestronglyMeasurable
    exact Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hb ξ
  refine ⟨hm,(integral_mono hm hi hb).trans ((div_le_iff₀ hw).mp ?_)⟩
  simpa only [neg_zero,zero_div,Real.exp_zero,mul_one,scale,unitWeyl,positiveShellProfile] using!
    normalized_shell_directionalTail_le hd (s:=0) le_rfl (t:=0) le_rfl zero_le_one 3 e he

end SharpPlane
end HighDimensionalNeumannPolya
