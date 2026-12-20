module

public import HighDimensionalNeumannPolya.SharpOperators
public import HighDimensionalNeumannPolya.SharpVarianceIntegral
public import HighDimensionalNeumannPolya.GramTrace
public import HighDimensionalNeumannPolya.WeightedDoubleTrace

/-!
The Hilbert–Schmidt integral for a positive compression and its
specialization to the unregularized energy shell.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem positionSandwich_hs_integral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    (m : BoundedSymbol (Point d)) (hm : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2)) :
    (hilbertSchmidtSq (m.operator volume * positionProjection Ω * m.operator volume)).toReal =
      domainVolume (Ω : Set (Point d)) * ∫ v, (∫ ξ, ‖m.symbol ξ‖ ^ 2 * ‖m.symbol (ξ + v)‖ ^ 2)
        ∂indicatorSpectrum Ω hfinite := by
  let a := multiplierSandwichRow m m (positionRow Ω hfinite)
  let K := fun ξ η => m.symbol ξ * positionKernel Ω ξ η * m.symbol η
  let A := m.operator volume * positionProjection Ω * m.operator volume
  have hA : IsHilbertSchmidt A :=
    (positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m hm).comp_right _
  have hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ :=
    by
      unfold A
      rw [mul_assoc]
      exact multiplierSandwich_rows m m _ _ (positionProjection_rows Ω hfinite)
  have hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η) :=
    multiplierSandwichRow_coeFn m m _ _ (positionRow_conj_kernel Ω hfinite)
  have hmeas : Measurable (Function.uncurry K) :=
    ((m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)).mul
      (m.measurable.comp measurable_snd)
  have heq (ξ η : Point d) :
      ‖K ξ η‖ ^ 2 = (‖m.symbol ξ‖ ^ 2 * ‖m.symbol η‖ ^ 2) * ‖positionKernel Ω ξ η‖ ^ 2 := by
    simp only [K, norm_mul]
    ring
  have hi := kernel_norm_sq_integrable hA a K hrow hK hmeas
  have ht := hilbertSchmidtSq_toReal_eq_integral_kernel hA a K hrow hK hmeas
  simp_rw [heq] at hi ht
  exact ht.trans (integral_positionKernel_sq_weight Ω hfinite hpos
    (fun ξ η => ‖m.symbol ξ‖ ^ 2 * ‖m.symbol η‖ ^ 2) hi)

theorem operatorTrace_sharpC_square (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) :
    operatorTrace (sharpC Ω * sharpC Ω) =
      ((domainVolume (Ω : Set (Point d)) *
        ∫ v, positiveShellOverlap v ∂indicatorSpectrum Ω hfinite : ℝ) : ℂ) := by
  have hs : IsHilbertSchmidt (sharpC Ω) := (sharpK_positionProjection_hs Ω hfinite).comp_right _
  have ht := operatorTrace_adjoint_comp_self hs
  rw [(sharpC_positive Ω).isSymmetric.clm_adjoint_eq, ← ContinuousLinearMap.mul_def] at ht
  refine ht.trans (congrArg (fun x : ℝ => (x : ℂ)) ?_)
  have hi := positionSandwich_hs_integral Ω hfinite hpos (sharpRootSymbol d)
    (shellProfileSymbol_norm_sq_integrable _ _ _)
  have heq (ξ : Point d) : ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 = positiveShell d 0 ξ := by
    simp only [sharpRootSymbol, shellProfileSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt', positiveShell]
  simp_rw [heq] at hi
  exact hi

end HighDimensionalNeumannPolya
