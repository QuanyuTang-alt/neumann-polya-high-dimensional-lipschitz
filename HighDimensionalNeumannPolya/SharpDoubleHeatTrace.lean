module

public import HighDimensionalNeumannPolya.SharpOperators
public import HighDimensionalNeumannPolya.MidpointTraceHeat

/-! A dimensional bound for Tr C [Ξ,[Ξ,C]], summed over the coordinates.
The extra second moment in displacement removes the bulk Weyl term. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem momentumDouble_sharpC (Ω : Opens (Point d)) :
    momentumDoubleCommutator 0 (sharpC Ω) = sharpRootDoubleCommutator Ω 0 :=
  (momentumDoubleCommutator_sandwich 0 (sharpRootSymbol d) (sharpRootSymbol d)
    (positionProjection Ω)).symm

def sharpDoubleTraceConstant : ℝ := midpointConstant 2 * Real.exp 1 * midpointHeatConstant 1

theorem sharpDoubleTraceConstant_pos : 0 < sharpDoubleTraceConstant :=
  mul_pos (mul_pos (midpointConstant_pos _) (Real.exp_pos _)) (midpointHeatConstant_pos _)

theorem sharpDouble_kernel_norm_le (Ω : Opens (Point d)) (ξ η : Point d) :
    ‖⟪(sharpRootSymbol d).symbol ξ * positionKernel Ω ξ η * (sharpRootSymbol d).symbol η,
        weightedDoubleKernel Ω Real.sqrt 0 ξ η⟫_ℂ‖ ≤ midpointKernelDensity Ω 2 1 0 (ξ, η) := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h := rootProduct_sq_le_overlap sharpRoot_abs_le_sqrt sharpRoot_edgeBounds.zero 0 ξ η
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg (momentumLength (η - ξ))))
      (sq_nonneg ‖positionKernel Ω ξ η‖))
  simp only [sharpRootSymbol, shellProfileSymbol, weightedDoubleKernel, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_pow, abs_of_nonneg (momentumLength_nonneg _)]
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem operatorTrace_sharpC_double_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    ‖operatorTrace (sharpC Ω * momentumDoubleCommutator 0 (sharpC Ω))‖ ≤
      sharpDoubleTraceConstant * relativeHeatMass Ω hfinite := by
  let m := sharpRootSymbol d
  let a := multiplierSandwichRow m m (positionRow Ω hfinite)
  let K := fun ξ η => m.symbol ξ * positionKernel Ω ξ η * m.symbol η
  let L := weightedDoubleKernel Ω Real.sqrt 0
  let b := weightedDoubleRow Ω hfinite sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0
  have hA : IsHilbertSchmidt (sharpC Ω) := (sharpK_positionProjection_hs Ω hfinite).comp_right _
  have hB : IsHilbertSchmidt (sharpRootDoubleCommutator Ω 0) :=
    (sharpRootDoubleCommutator_heat_le Ω hfinite hpos hd le_rfl zero_le_one).trans_lt
      ENNReal.ofReal_lt_top
  have hrow : ∀ f, sharpC Ω f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ := by
    rw [sharpC, mul_assoc]
    exact multiplierSandwich_rows m m _ _ (positionProjection_rows Ω hfinite)
  have hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η) :=
    multiplierSandwichRow_coeFn m m _ _ (positionRow_conj_kernel Ω hfinite)
  have hmeas : Measurable (Function.uncurry K) :=
    ((m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)).mul
      (m.measurable.comp measurable_snd)
  have hrow' := weightedDouble_rows Ω hfinite sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0
  have hL := weightedDoubleRow_coeFn Ω hfinite sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0
  have hmeas' := measurable_weightedDoubleKernel Ω hfinite Real.continuous_sqrt.measurable 0
  have hi := kernel_pairing_integrable hA hB a b K L hrow hrow' hK hL hmeas hmeas'
  have ht := (operatorTrace_adjoint_mul_eq_integral_kernel
    hA hB a b K L hrow hrow' hK hL hmeas hmeas').2
  rw [(sharpC_positive Ω).isSymmetric.clm_adjoint_eq, ← integral_prod _ hi] at ht
  rw [momentumDouble_sharpC, ht]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (integrable_midpointKernelDensity Ω hfinite hpos hd 2
      (n := 1) le_rfl le_rfl zero_le_one)
      (fun z => sharpDouble_kernel_norm_le Ω z.1 z.2)).trans
      (integral_midpointKernelDensity_heat_le Ω hfinite hpos hd 2 le_rfl le_rfl zero_le_one))

end HighDimensionalNeumannPolya
