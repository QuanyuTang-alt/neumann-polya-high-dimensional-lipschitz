module

public import HighDimensionalNeumannPolya.AngularKernelAverage
public import HighDimensionalNeumannPolya.WholeSpaceHeat

/-!
The source's averaged angular-edge bound for the actual position
projection and its heat-damped companion, with fixed endpoint weights.
Support and boundedness alone suffice; no commutator estimate is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem boundedSymbols_endpoint_product_sq_le (β : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e ξ η : Point d) :
    ‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 ≤
      ((l.bound : ℝ) * u.bound) ^ 2 * frozenPolynomialOverlap β 0 t e (η - ξ) ξ := by
  by_cases hξ : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t ξ
  · by_cases hη : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t η
    · have hmem : ξ ∈ frozenSupportIntersection β t (η - ξ) := by
        change 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t ξ ∧
          0 ≤ frozenXSymbol β ((d : ℝ) / 2) t (ξ + (η - ξ))
        simpa only [add_sub_cancel] using And.intro hξ hη
      rw [frozenPolynomialOverlap, indicator_of_mem hmem, pow_zero, mul_one, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (l.norm_le ξ) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (u.norm_le η) 2)
        (sq_nonneg _) (sq_nonneg _)
    · rw [hu η (lt_of_not_ge hη), norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (sq_nonneg _) (frozenPolynomialOverlap_nonneg β 0 t e (η - ξ) ξ)
  · rw [hl ξ (lt_of_not_ge hξ), norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) (frozenPolynomialOverlap_nonneg β 0 t e (η - ξ) ξ)

theorem weighted_position_displacement_sq_le (Ω : Opens (Point d)) (β : ℝ≥0)
    (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) :
    (∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
      (‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2 *
        momentumLength (η - ξ) ^ 2)) ≤
      ENNReal.ofReal (((l.bound : ℝ) * u.bound) ^ 2) * frozenPositionKernelSq Ω β 0 1 t e := by
  unfold frozenPositionKernelSq
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  apply lintegral_mono
  intro η
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (boundedSymbols_endpoint_product_sq_le β t l u hl hu e ξ η) (sq_nonneg _))
    (sq_nonneg _)).trans_eq (by ring)

theorem averaged_position_angular_edge_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε β : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫⁻ U, hilbertSchmidtSq ((l.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω)).comp
        (u.operator volume))) ∂frameAverage d) ≤ ENNReal.ofReal
      ((3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d) *
        (((l.bound : ℝ) * u.bound) ^ 2 *
          frozenOverlapMassBound β 0 T * displacementGaussianHeatConstant (fullWeightExponent β / 32) 1) *
            relativeHeatMass Ω hfinite) := by
  have hkm : Measurable (fun z : Point d × Point d => positionKernel Ω z.1 z.2) := by
    exact ((continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)).comp
      (continuous_fst.sub continuous_snd)).measurable
  have h := averaged_angularCommutator_hilbertSchmidtSq_le (by omega : 0 < d)
    ε r a ha hr l u (positionProjection Ω) (positionRow Ω hfinite) (positionKernel Ω)
    (positionProjection_rows Ω hfinite) (positionRow_conj_kernel Ω hfinite) hkm
  have hweight := weighted_position_displacement_sq_le Ω β t l u hl hu e
  have hheat := frozenPositionKernelSq_heat_le Ω hfinite hpos hd β 0
    (by norm_num : 1 ≤ 1) ht htT hp e he
  have h' := h.trans (mul_le_mul' (le_refl _)
    (hweight.trans (mul_le_mul' (le_refl _) hheat)))
  apply h'.trans_eq
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤
      3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤
      (3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d) * ((l.bound : ℝ) * u.bound) ^ 2)]
  congr 1
  unfold relativeHeatMass
  ring

theorem weighted_damped_position_displacement_sq_le (Ω : Opens (Point d)) (β : ℝ≥0)
    (t : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) :
    (∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
      (‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 *
        ‖(dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
          positionKernel Ω ξ η‖ ^ 2 * momentumLength (η - ξ) ^ 2)) ≤
      ENNReal.ofReal (((l.bound : ℝ) * u.bound) ^ 2) * frozenPositionKernelSq Ω β 0 3 t e := by
  unfold frozenPositionKernelSq
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  apply lintegral_mono
  intro η
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : momentumLength (ξ - η) = momentumLength (η - ξ) := by
    unfold momentumLength
    rw [norm_sub_rev]
  have hτr : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hq := dampedDisplacement_sq_le hτr (sq_nonneg (momentumLength (η - ξ)))
  rw [← pow_mul] at hq
  have hw := boundedSymbols_endpoint_product_sq_le β t l u hl hu e ξ η
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, he]
  calc
    _ ≤ (((l.bound : ℝ) * u.bound) ^ 2 *
          frozenPolynomialOverlap β 0 t e (η - ξ) ξ) *
        (momentumLength (η - ξ) ^ 4 * ‖positionKernel Ω ξ η‖ ^ 2) *
          momentumLength (η - ξ) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hw
          (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (frozenPolynomialOverlap_nonneg β 0 t e (η - ξ) ξ)))
        (sq_nonneg _)
    _ = _ := by ring

theorem averaged_damped_position_angular_edge_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε β : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫⁻ U, hilbertSchmidtSq ((l.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ)).comp
        (u.operator volume))) ∂frameAverage d) ≤ ENNReal.ofReal
      ((3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d) *
        (((l.bound : ℝ) * u.bound) ^ 2 *
          frozenOverlapMassBound β 0 T * displacementGaussianHeatConstant (fullWeightExponent β / 32) 3) *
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
  have h := averaged_angularCommutator_hilbertSchmidtSq_le (by omega : 0 < d)
    ε r a ha hr l u (dampedPositionOperator Ω τ hτ)
    (dampedPositionRow Ω hfinite τ hτ) k
    (dampedPositionOperator_rows Ω hfinite hτ) (dampedPositionRow_conj_kernel Ω hfinite hτ) hkm
  have hweight := weighted_damped_position_displacement_sq_le Ω β t hτ l u hl hu e
  have hheat := frozenPositionKernelSq_heat_le Ω hfinite hpos hd β 0
    (by norm_num : 1 ≤ 3) ht htT hp e he
  have h' := h.trans (mul_le_mul' (le_refl _)
    (hweight.trans (mul_le_mul' (le_refl _) hheat)))
  apply h'.trans_eq
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤
      3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤
      (3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 / d) * ((l.bound : ℝ) * u.bound) ^ 2)]
  congr 1
  unfold relativeHeatMass
  ring

end HighDimensionalNeumannPolya
