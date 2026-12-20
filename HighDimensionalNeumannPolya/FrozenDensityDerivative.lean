module

public import HighDimensionalNeumannPolya.FrozenSmoothDensity

/-! Translation-independent derivative costs for the one-dimensional
conditional laws, with the primary coordinate index kept explicit. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff NNReal
namespace HighDimensionalNeumannPolya

open ComplexNeumann
variable {δ ε : ℝ}

theorem frozenDensity_iterated (δ b x : ℝ) (k : ℕ) :
    iteratedDeriv k (frozenDensity δ b) x =
      δ⁻¹ * ((δ⁻¹)^k * iteratedDeriv k frozenProfile ((x-b)/δ)) := by
  have he : frozenDensity δ b = fun x => δ⁻¹ * frozenProfile (δ⁻¹ * (x-b)) := by
    funext x
    rw [frozenDensity, div_eq_inv_mul]
  rw [he, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const k (fun x => frozenProfile (δ⁻¹*x)) b,
    iteratedDeriv_comp_const_mul (frozenProfile_smooth.of_le (by simp)) δ⁻¹,
    div_eq_inv_mul]

def frozenProfileCost (k : ℕ) := ∫ x, ‖iteratedDeriv k frozenProfile x‖

theorem frozenProfileCost_nonneg (k : ℕ) : 0 ≤ frozenProfileCost k :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem frozenDensity_derivativeL1 (hδ : 0 < δ) (b : ℝ) (k : ℕ) :
    densityDerivativeL1 (fun x => (frozenDensity δ b x : ℂ)) k =
      (δ⁻¹)^k * frozenProfileCost k := by
  rw [densityDerivativeL1, iteratedDeriv_real_to_complex (frozenDensity_smooth δ b)]
  simp_rw [frozenDensity_iterated, Complex.norm_real, norm_mul, norm_pow,
    Real.norm_of_nonneg (inv_pos.mpr hδ).le]
  rw [integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun x => ‖iteratedDeriv k frozenProfile (x/δ)‖) b,
    Measure.integral_comp_div (fun x => ‖iteratedDeriv k frozenProfile x‖) δ,
    abs_of_pos hδ, smul_eq_mul, frozenProfileCost]
  field_simp

def baseWidth (ε : ℝ) (j : ℕ) := ε * decayWeight j / 2

theorem baseWidth_pos (hε : 0 < ε) (j : ℕ) : 0 < baseWidth ε j :=
  half_pos (mul_pos hε (decayWeight_pos _))

def primaryDensityCost (ε : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 25, ((ε/2)⁻¹)^k * frozenProfileCost k

theorem primaryDensityCost_nonneg (hε : 0 < ε) : 0 ≤ primaryDensityCost ε :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (frozenProfileCost_nonneg k)

theorem baseDensity_derivativeL1 (hε : 0 < ε) (j : ℕ) (b : ℝ) {k : ℕ} (hk : k ≤ 24) :
    densityDerivativeL1 (fun x => (frozenDensity (baseWidth ε j) b x : ℂ)) k ≤
      primaryDensityCost ε * (2 + (j : ℝ)) ^ 48 := by
  have he : (baseWidth ε j)⁻¹ = (ε/2)⁻¹ * ((j : ℝ)+1)^2 := by
    rw [baseWidth, decayWeight, mul_one_div, div_right_comm, inv_div, div_eq_inv_mul]
  have h1 : ((ε/2)⁻¹)^k * frozenProfileCost k ≤ primaryDensityCost ε :=
    Finset.single_le_sum (f := fun i => ((ε/2)⁻¹)^i * frozenProfileCost i)
      (fun i _ => mul_nonneg (by positivity) (frozenProfileCost_nonneg i))
      (Finset.mem_range.mpr (by omega : k < 25))
  rw [frozenDensity_derivativeL1 (baseWidth_pos hε j), he, mul_pow, ← pow_mul, mul_right_comm]
  refine mul_le_mul h1 ?_ (by positivity) (primaryDensityCost_nonneg hε)
  exact (pow_le_pow_left₀ (by positivity) (show (j : ℝ)+1 ≤ 2+j by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by omega))

theorem penaltyDensity_derivativeL1 (b : ℝ) {k : ℕ} (hk : k ≤ 24) :
    densityDerivativeL1 (fun x => (frozenDensity (1/2) b x : ℂ)) k ≤
      primaryDensityCost 1 := by
  rw [frozenDensity_derivativeL1 (by norm_num : (0:ℝ) < 1/2)]
  exact Finset.single_le_sum (f := fun i => (((1:ℝ)/2)⁻¹)^i * frozenProfileCost i)
    (fun i _ => mul_nonneg (by positivity) (frozenProfileCost_nonneg i))
    (Finset.mem_range.mpr (by omega : k < 25))

end HighDimensionalNeumannPolya
