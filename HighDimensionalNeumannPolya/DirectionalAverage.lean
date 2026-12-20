module

public import HighDimensionalNeumannPolya.GridDirectionalError

/-! The size of the two margins averaged over the actual Haar law. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)

def lineConstant (L a : ℝ) := frameMomentConstant 1 * principalConstant L a 1 + 1
def farConstant (L a : ℝ) (n : ℕ) := frameMomentConstant n * totalConstant L a n + 1

theorem lineConstant_pos {L : ℝ} (hL : 0 ≤ L) (a : ℝ) : 0 < lineConstant L a :=
  add_pos_of_nonneg_of_pos (mul_nonneg (frameMomentConstant_nonneg _)
    (principalConstant_nonneg hL a _)) zero_lt_one

theorem farConstant_pos {L : ℝ} (hL : 0 ≤ L) (a : ℝ) (n : ℕ) : 0 < farConstant L a n :=
  add_pos_of_nonneg_of_pos (mul_nonneg (frameMomentConstant_nonneg _)
    (totalConstant_nonneg hL a _)) zero_lt_one

variable {a : ℝ} {n : ℕ} (hd : 0 < d) (hp : 0 < volume (C.Ω : Set (Point d))) (ha : 0 < a)
include hd hp ha

theorem line_average (i : Fin d) :
    (∫ U, C.line a i U ∂frameAverage d) ≤ (d:ℝ)⁻¹ * (lineConstant C.L a * C.S) := by
  have h := (movingMoment_average hd ha 1 C.int_main C.main_nonneg i).trans
    (mul_le_mul_of_nonneg_left (C.radial_main hp ha (by decide : 1 ≤ 1))
      (frameMomentConstant_nonneg _))
  rw [pow_one,← le_inv_mul_iff₀ (by positivity : 0 < (d:ℝ))] at h
  unfold line
  rw [integral_add (movingMoment_integrable ha 1 C.int_main i) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  exact (add_le_add h le_rfl).trans_eq (by unfold lineConstant; ring)

theorem far_average (hn : 1 ≤ n) :
    (∫ U, C.far a n U ∂frameAverage d) ≤
      ((d:ℝ)^n)⁻¹ * ((d:ℝ)^2 * farConstant C.L a n * C.S) := by
  have hi (i : Fin d) := movingMoment_integrable ha n C.int_full i
  have h (i : Fin d) := (le_inv_mul_iff₀ (by positivity : 0 < (d:ℝ)^n)).mpr
    ((movingMoment_average hd ha n C.int_full C.full_nonneg i).trans
      (mul_le_mul_of_nonneg_left (C.radial_full hd hp ha hn) (frameMomentConstant_nonneg _)))
  unfold far
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)]
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := le_mul_of_one_le_left (mul_nonneg (by positivity : 0 ≤ ((d:ℝ)^n)⁻¹) C.S_nonneg)
    (one_le_pow₀ (n:=2) h₁)
  refine (add_le_add (Finset.sum_le_sum fun i _ => h i) hl).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,farConstant]
  ring

end GridSource
end HighDimensionalNeumannPolya
