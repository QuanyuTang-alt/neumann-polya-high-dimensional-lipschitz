module

public import HighDimensionalNeumannPolya.FrequencyArithmetic
public import HighDimensionalNeumannPolya.DenominatorNormalization

/-!
Algebra and positive square roots of actual coefficient multipliers.
The inverse square-root identity follows from positivity and square-root
uniqueness, without identifying pointwise values with essential spectra.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ} {R : ℝ≥0}

namespace FrequencyWeight

def add (a b : FrequencyWeight d R) : FrequencyWeight d R where
  symbol := fun ξ => a.symbol ξ + b.symbol ξ
  measurable := a.measurable.add b.measurable
  bound := a.bound + b.bound
  abs_le ξ hξ := (abs_add_le _ _).trans (add_le_add (a.abs_le ξ hξ) (b.abs_le ξ hξ))

def mul (a b : FrequencyWeight d R) : FrequencyWeight d R where
  symbol := fun ξ => a.symbol ξ * b.symbol ξ
  measurable := a.measurable.mul b.measurable
  bound := a.bound * b.bound
  abs_le ξ hξ := by
    rw [abs_mul]
    exact mul_le_mul (a.abs_le ξ hξ) (b.abs_le ξ hξ) (abs_nonneg _) a.bound.coe_nonneg

def scale (c : ℝ) (a : FrequencyWeight d R) : FrequencyWeight d R where
  symbol := fun ξ => c * a.symbol ξ
  measurable := a.measurable.const_mul c
  bound := ⟨|c| * a.bound, by positivity⟩
  abs_le ξ hξ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (a.abs_le ξ hξ) (abs_nonneg _)

theorem operator_eq_of_coeFn (a : FrequencyWeight d R)
    (T : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R)
    (hT : ∀ u, (T u).val =ᵐ[volume] fun ξ => (a.symbol ξ : ℂ) * u.val ξ) :
    a.operator = T := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  exact (a.operator_coeFn u).trans (hT u).symm

theorem add_operator (a b : FrequencyWeight d R) :
    (a.add b).operator = a.operator + b.operator := by
  apply operator_eq_of_coeFn
  intro u
  filter_upwards [coefficient_add_coeFn (a.operator u) (b.operator u),
    a.operator_coeFn u, b.operator_coeFn u] with ξ ha hb hc
  change (a.operator u + b.operator u).val ξ = _
  rw [ha, hb, hc]
  change (a.symbol ξ : ℂ) * u.val ξ + (b.symbol ξ : ℂ) * u.val ξ =
    ((a.symbol ξ + b.symbol ξ : ℝ) : ℂ) * u.val ξ
  rw [Complex.ofReal_add, add_mul]

theorem mul_operator (a b : FrequencyWeight d R) :
    (a.mul b).operator = a.operator * b.operator := by
  apply operator_eq_of_coeFn
  intro u
  filter_upwards [a.operator_coeFn (b.operator u), b.operator_coeFn u] with ξ ha hb
  change (a.operator (b.operator u)).val ξ = _
  rw [ha, hb]
  change (a.symbol ξ : ℂ) * ((b.symbol ξ : ℂ) * u.val ξ) =
    ((a.symbol ξ * b.symbol ξ : ℝ) : ℂ) * u.val ξ
  rw [Complex.ofReal_mul, mul_assoc]

theorem scale_operator (c : ℝ) (a : FrequencyWeight d R) :
    (a.scale c).operator = (c : ℂ) • a.operator := by
  apply operator_eq_of_coeFn
  intro u
  filter_upwards [coefficient_smul_coeFn (c : ℂ) (a.operator u),
    a.operator_coeFn u] with ξ hs ha
  change ((c : ℂ) • a.operator u).val ξ = _
  rw [hs, ha]
  change (c : ℂ) * ((a.symbol ξ : ℂ) * u.val ξ) =
    ((c * a.symbol ξ : ℝ) : ℂ) * u.val ξ
  rw [Complex.ofReal_mul, mul_assoc]

theorem operator_eq_of_pointwise_eq (a b : FrequencyWeight d R)
    (h : ∀ ξ, a.symbol ξ = b.symbol ξ) : a.operator = b.operator := by
  apply a.operator_eq_of_coeFn
  intro u
  exact (b.operator_coeFn u).trans (Filter.Eventually.of_forall fun ξ => by
    change (b.symbol ξ : ℂ) * u.val ξ = (a.symbol ξ : ℂ) * u.val ξ
    rw [h ξ])

theorem operator_nonneg (a : FrequencyWeight d R) (ha : ∀ ξ, 0 ≤ a.symbol ξ) :
    0 ≤ a.operator := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact ⟨a.operator_selfAdjoint.isSymmetric, fun u => by
    have hs := a.operator_selfAdjoint.isSymmetric u u
    exact (a.operator_nonnegative ha u).trans_eq (congrArg Complex.re hs.symm)⟩

def sqrt (a : FrequencyWeight d R) : FrequencyWeight d R where
  symbol := fun ξ => Real.sqrt (a.symbol ξ)
  measurable := a.measurable.sqrt
  bound := ⟨Real.sqrt a.bound, Real.sqrt_nonneg _⟩
  abs_le ξ hξ := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (a.abs_le ξ hξ))

theorem sqrt_mul_sqrt_operator (a : FrequencyWeight d R) (ha : ∀ ξ, 0 ≤ a.symbol ξ) :
    a.sqrt.operator * a.sqrt.operator = a.operator := by
  rw [← mul_operator]
  apply operator_eq_of_pointwise_eq
  intro ξ
  change Real.sqrt (a.symbol ξ) * Real.sqrt (a.symbol ξ) = a.symbol ξ
  exact Real.mul_self_sqrt (ha ξ)

def inverseSqrt (a : FrequencyWeight d R) (δ : ℝ) (hδ : 0 < δ)
    (ha : ∀ ξ, δ ≤ a.symbol ξ) : FrequencyWeight d R where
  symbol := fun ξ => (Real.sqrt (a.symbol ξ))⁻¹
  measurable := a.measurable.sqrt.inv
  bound := ⟨(Real.sqrt δ)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _)⟩
  abs_le ξ _ := by
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hδ.trans_le (ha ξ))))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt (ha ξ))

theorem inverseSqrt_mul_sqrt (a : FrequencyWeight d R) (δ : ℝ) (hδ : 0 < δ)
    (ha : ∀ ξ, δ ≤ a.symbol ξ) :
    (a.inverseSqrt δ hδ ha).operator * a.sqrt.operator = 1 := by
  rw [← mul_operator]
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [((a.inverseSqrt δ hδ ha).mul a.sqrt).operator_coeFn u] with ξ hξ
  change (((a.inverseSqrt δ hδ ha).mul a.sqrt).operator u).val ξ = u.val ξ
  rw [hξ]
  change (((Real.sqrt (a.symbol ξ))⁻¹ * Real.sqrt (a.symbol ξ) : ℝ) : ℂ) *
    u.val ξ = u.val ξ
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hδ.trans_le (ha ξ))).ne', Complex.ofReal_one,
    one_mul]

theorem inverseSqrt_operator (a : FrequencyWeight d R) (δ : ℝ) (hδ : 0 < δ)
    (ha : ∀ ξ, δ ≤ a.symbol ξ) :
    inverseDenominatorSqrt a.operator = (a.inverseSqrt δ hδ ha).operator := by
  have hA : IsStrictlyPositive a.operator := by
    apply operator_strictlyPositive_of_lower_bound a.operator a.operator_selfAdjoint hδ
    intro u
    rw [coefficient_symbol_inner_eq_integral a.operator a.symbol u (a.operator_coeFn u),
      ← coefficient_norm_sq_integral u, ← integral_const_mul]
    apply integral_mono ((coefficient_norm_sq_integrable u).const_mul δ)
      (coefficient_symbol_inner_integrable a.operator a.symbol u (a.operator_coeFn u))
    intro ξ
    exact mul_le_mul_of_nonneg_right (ha ξ) (sq_nonneg _)
  exact inverseDenominatorSqrt_eq_of_positive_square_root_inverse a.operator a.sqrt.operator
    (a.inverseSqrt δ hδ ha).operator hA
    (a.sqrt.operator_nonneg fun ξ => Real.sqrt_nonneg _)
    (a.sqrt_mul_sqrt_operator fun ξ => hδ.le.trans (ha ξ))
    (a.inverseSqrt_mul_sqrt δ hδ ha)

theorem inverseDenominatorSqrt_coeFn (a : FrequencyWeight d R) (δ : ℝ) (hδ : 0 < δ)
    (ha : ∀ ξ, δ ≤ a.symbol ξ) (u : frequencySpace (d := d) R) :
    (inverseDenominatorSqrt a.operator u).val =ᵐ[volume]
      fun ξ => (((Real.sqrt (a.symbol ξ))⁻¹ : ℝ) : ℂ) * u.val ξ := by
  rw [a.inverseSqrt_operator δ hδ ha]
  exact (a.inverseSqrt δ hδ ha).operator_coeFn u

end FrequencyWeight

end HighDimensionalNeumannPolya.ComplexNeumann
