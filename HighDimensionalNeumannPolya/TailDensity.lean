module

public import HighDimensionalNeumannPolya.TailProfile
public import HighDimensionalNeumannPolya.SpatialDensitySandwichBounds

/-! Position-space mass formula for any real, square-integrable
spatial localization of the filtered operator. -/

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
open SharpPlane
open scoped FourierTransform
variable (a : BoundedSymbol (Point X.d))
    (ha : MemLp a.symbol 2 volume)
    (hr : ∀ y, (starRingEnd ℂ) (a.symbol y) = a.symbol y)

theorem weighted_gamma (hd : 4 ≤ X.d) (ha : MemLp a.symbol 2 volume) :
    Integrable (fun y => ‖a.symbol y‖ ^ 2 * X.gamma hq y) := by
  have hi := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  apply (hi.mul_const scale).mono'
  · exact hi.aestronglyMeasurable.mul (X.gamma_smooth hq).continuous.aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (X.gamma_nonneg hq y))]
  exact mul_le_mul_of_nonneg_left (X.gamma_le hq hd y) (sq_nonneg _)

theorem mass_rows (f : FreeL2 X.d) :
    (mixedFourierFactor a (sharpRootSymbol X.d) * X.F hq) f =ᵐ[volume]
      fun y => ⟪(starRingEnd ℂ) (a.symbol y) • X.F hq (plane y), f⟫_ℂ := by
  let g := sharpK X.d (X.F hq f)
  change a.operator volume (𝓕⁻ g) =ᵐ[volume] _
  filter_upwards [a.operator_coeFn volume (𝓕⁻ g),
    inverseFourierL2_ae_eq_integral g (frequency_integrable (support _))] with y h₁ h₂
  rw [h₁,h₂,inner_smul_left,starRingEnd_self_apply,
    symmetric_inner_eq (X.F_self hq).isSymmetric,SharpPlane.eval]

set_option maxHeartbeats 900000 in
include hr in
theorem mass_hs_eq :
    hilbertSchmidtSq (X.F hq * sharpK X.d * fourierConjugateSymbol a) =
      hilbertSchmidtSq (mixedFourierFactor a (sharpRootSymbol X.d) * X.F hq) := by
  rw [← hilbertSchmidtSq_adjoint,sharp_adjoint_mul,sharp_adjoint_mul,
    (X.F_self hq).adjoint_eq,(sharpK_selfAdjoint _).adjoint_eq,
    (fourierDensity_selfAdjoint a hr).adjoint_eq]
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (FreeL2 X.d)
  rw [hilbertSchmidtSq_eq_hilbertBasis_tsum _ b,hilbertSchmidtSq_eq_hilbertBasis_tsum _ b]
  apply tsum_congr
  intro i
  change ENNReal.ofReal (‖𝓕 ((mixedFourierFactor a (sharpRootSymbol X.d) * X.F hq)
    (b i))‖^2) = _
  rw [Lp.norm_fourier_eq]

include ha hr in
theorem gamma_hs (hd : 4 ≤ X.d) :
    IsHilbertSchmidt (X.F hq * sharpK X.d * fourierConjugateSymbol a) ∧
    hilbertSchmidtNorm (X.F hq * sharpK X.d * fourierConjugateSymbol a) ^ 2 =
      unitWeyl X.d * ∫ y, ‖a.symbol y‖ ^ 2 * X.gamma hq y := by
  have hw := unitWeyl_pos X.dim_pos
  have hi := X.weighted_gamma hq a hd ha
  have hn (y : Point X.d) : 0 ≤ unitWeyl X.d * (‖a.symbol y‖ ^ 2 * X.gamma hq y) :=
    mul_nonneg hw.le (mul_nonneg (sq_nonneg _) (X.gamma_nonneg hq y))
  have he (y : Point X.d) : ‖(starRingEnd ℂ) (a.symbol y) • X.F hq (plane y)‖^2 =
      unitWeyl X.d * (‖a.symbol y‖ ^ 2 * X.gamma hq y) := by
    rw [norm_smul,Complex.norm_conj,mul_pow,gamma,mul_left_comm,
      mul_div_cancel₀ _ hw.ne']
  rw [IsHilbertSchmidt,hilbertSchmidtNorm_sq,X.mass_hs_eq hq a hr,
    hilbertSchmidtSq_eq_lintegral_rows _ _ (X.mass_rows hq a)]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn),integral_const_mul]
  exact ⟨ENNReal.ofReal_lt_top,rfl⟩

end NormalizedDomain
end HighDimensionalNeumannPolya
