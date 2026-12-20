module

public import HighDimensionalNeumannPolya.AngularSupportedAverage
public import HighDimensionalNeumannPolya.SupportedSquarePosition

/-!
Coordinate-summed intrinsic Hilbert--Schmidt squares for supported
commutators. The larger momentum shell is exactly one at both retained
endpoints, and the coordinate sum is the physical squared displacement.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sum_momentumSymbol_norm_sub_sq (ξ η : Point d) :
    (∑ i : Fin d, ‖momentumSymbol i ξ - momentumSymbol i η‖ ^ 2) =
      momentumLength (η - ξ) ^ 2 := by
  have h := congrArg Complex.re (sum_momentumSymbol_sub_sq ξ η)
  simp only [Complex.re_sum, momentumSymbol, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa only [momentumSymbol, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, momentumLength, mul_pow, norm_sub_rev] using h

theorem supported_coordinate_kernel_norm_sum (β : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (k : Point d → Point d → ℂ) (ξ η : Point d) :
    (∑ i : Fin d, ‖l.symbol ξ *
      (((shellMomentumSymbol (supportedMomentumShellTime (d := d) β t) i).symbol ξ -
        (shellMomentumSymbol (supportedMomentumShellTime (d := d) β t) i).symbol η) *
          k ξ η) * u.symbol η‖ ^ 2) =
      ‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 * ‖k ξ η‖ ^ 2 *
        momentumLength (η - ξ) ^ 2 := by
  by_cases hξ : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t ξ
  · by_cases hη : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t η
    · simp_rw [shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos β t ξ hξ),
        shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos β t η hη),
        norm_mul, mul_pow]
      calc
        _ = (‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 * ‖k ξ η‖ ^ 2) *
            ∑ i : Fin d, ‖momentumSymbol i ξ - momentumSymbol i η‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [sum_momentumSymbol_norm_sub_sq]
    · simp only [hu η (lt_of_not_ge hη), mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, mul_zero, zero_mul]
  · simp only [hl ξ (lt_of_not_ge hξ), zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]

theorem sum_supported_coordinateCommutator_hilbertSchmidtSq (β : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (A : FreeL2 d →L[ℂ] FreeL2 d) (row : Point d → FreeL2 d)
    (k : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪row ξ, f⟫_ℂ)
    (hk : ∀ ξ, row ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (k ξ η))
    (hkm : Measurable (fun z : Point d × Point d => k z.1 z.2)) :
    (∑ i : Fin d, hilbertSchmidtSq ((l.operator volume).comp
      ((multiplierCommutator (shellMomentumSymbol (supportedMomentumShellTime (d := d) β t) i) A).comp
        (u.operator volume)))) =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
        (‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 * ‖k ξ η‖ ^ 2 *
          momentumLength (η - ξ) ^ 2) := by
  let c (i : Fin d) := shellMomentumSymbol (supportedMomentumShellTime (d := d) β t) i
  let f (i : Fin d) (z : Point d × Point d) :=
    ENNReal.ofReal (‖l.symbol z.1 * ((c i).symbol z.1 - (c i).symbol z.2) *
      k z.1 z.2 * u.symbol z.2‖ ^ 2)
  have hm (i : Fin d) : Measurable (f i) :=
    ENNReal.measurable_ofReal.comp
      (((((l.measurable.comp measurable_fst).mul
        (((c i).measurable.comp measurable_fst).sub ((c i).measurable.comp measurable_snd))).mul
          hkm).mul (u.measurable.comp measurable_snd)).norm.pow_const 2)
  have he (i : Fin d) :
      hilbertSchmidtSq ((l.operator volume).comp
        ((multiplierCommutator (c i) A).comp (u.operator volume))) =
          ∫⁻ z : Point d × Point d, f i z ∂volume.prod volume := by
    rw [multiplierSandwich_hilbertSchmidtSq_eq l u _
      (multiplierCommutatorRow (c i) row) _
      (multiplierCommutator_rows (c i) A row hrow)
      (multiplierCommutatorRow_coeFn (c i) row k hk),
      lintegral_prod _ (hm i).aemeasurable]
    simp only [f, mul_assoc]
  change (∑ i : Fin d, hilbertSchmidtSq ((l.operator volume).comp
    ((multiplierCommutator (c i) A).comp (u.operator volume)))) = _
  simp_rw [he]
  rw [← lintegral_finsetSum Finset.univ (fun i _ => hm i)]
  have hpoint (z : Point d × Point d) :
      (∑ i : Fin d, f i z) = ENNReal.ofReal
        (‖l.symbol z.1‖ ^ 2 * ‖u.symbol z.2‖ ^ 2 * ‖k z.1 z.2‖ ^ 2 *
          momentumLength (z.2 - z.1) ^ 2) := by
    unfold f
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    congr 1
    simpa only [c, mul_assoc] using supported_coordinate_kernel_norm_sum β t l u hl hu k z.1 z.2
  simp_rw [hpoint]
  have hmw : Measurable (fun z : Point d × Point d => ENNReal.ofReal
      (‖l.symbol z.1‖ ^ 2 * ‖u.symbol z.2‖ ^ 2 * ‖k z.1 z.2‖ ^ 2 *
        momentumLength (z.2 - z.1) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((((l.measurable.comp measurable_fst).norm.pow_const 2).mul
        ((u.measurable.comp measurable_snd).norm.pow_const 2)).mul
          (hkm.norm.pow_const 2)).mul
          ((continuous_momentumLength.comp (continuous_snd.sub continuous_fst)).pow 2).measurable)
  exact lintegral_prod _ hmw.aemeasurable

theorem sum_position_coordinate_edges_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (β : ℝ≥0)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) :
    (∑ i : Fin d, hilbertSchmidtSq ((l.operator volume).comp
      ((multiplierCommutator (shellMomentumSymbol (supportedMomentumShellTime (d := d) β t) i)
        (positionProjection Ω)).comp (u.operator volume)))) ≤ ENNReal.ofReal
      (((l.bound : ℝ) * u.bound) ^ 2 *
        frozenOverlapMassBound β 0 T * displacementGaussianHeatConstant (fullWeightExponent β / 32) 1 *
          relativeHeatMass Ω hfinite) := by
  have hkm : Measurable (fun z : Point d × Point d => positionKernel Ω z.1 z.2) :=
    ((continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)).comp
      (continuous_fst.sub continuous_snd)).measurable
  rw [sum_supported_coordinateCommutator_hilbertSchmidtSq β t l u hl hu
    (positionProjection Ω) (positionRow Ω hfinite) (positionKernel Ω)
    (positionProjection_rows Ω hfinite) (positionRow_conj_kernel Ω hfinite) hkm]
  have h := (weighted_position_displacement_sq_le Ω β t l u hl hu e).trans
    (mul_le_mul' (le_refl _) (frozenPositionKernelSq_heat_le Ω hfinite hpos hd β 0
      (by norm_num : 1 ≤ 1) ht htT hp e he))
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact h.trans_eq (by congr 1; unfold relativeHeatMass; ring)

theorem sum_damped_position_coordinate_edges_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (β : ℝ≥0)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) :
    (∑ i : Fin d, hilbertSchmidtSq ((l.operator volume).comp
      ((multiplierCommutator (shellMomentumSymbol (supportedMomentumShellTime (d := d) β t) i)
        (dampedPositionOperator Ω τ hτ)).comp (u.operator volume)))) ≤ ENNReal.ofReal
      (((l.bound : ℝ) * u.bound) ^ 2 *
        frozenOverlapMassBound β 0 T * displacementGaussianHeatConstant (fullWeightExponent β / 32) 3 *
          relativeHeatMass Ω hfinite) := by
  let k (ξ η : Point d) :=
    (dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) * positionKernel Ω ξ η
  have hkm : Measurable (fun z : Point d × Point d => k z.1 z.2) := by
    have hp : Continuous (fun z : Point d × Point d =>
        dampedDisplacement τ (momentumLength (z.1 - z.2) ^ 2)) := by
      unfold dampedDisplacement
      exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_momentumLength.comp (continuous_fst.sub continuous_snd)).pow 2)))).div_const _
    exact (Complex.continuous_ofReal.measurable.comp hp.measurable).mul
      (((continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)).comp
        (continuous_fst.sub continuous_snd)).measurable)
  rw [sum_supported_coordinateCommutator_hilbertSchmidtSq β t l u hl hu
    (dampedPositionOperator Ω τ hτ) (dampedPositionRow Ω hfinite τ hτ) k
    (dampedPositionOperator_rows Ω hfinite hτ) (dampedPositionRow_conj_kernel Ω hfinite hτ) hkm]
  have h := (weighted_damped_position_displacement_sq_le Ω β t hτ l u hl hu e).trans
    (mul_le_mul' (le_refl _) (frozenPositionKernelSq_heat_le Ω hfinite hpos hd β 0
      (by norm_num : 1 ≤ 3) ht htT hp e he))
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact h.trans_eq (by congr 1; unfold relativeHeatMass; ring)

end HighDimensionalNeumannPolya
