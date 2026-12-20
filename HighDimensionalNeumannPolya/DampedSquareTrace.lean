module

public import HighDimensionalNeumannPolya.DampedSquarePosition

/-!
Zero isolated trace and actual single-projection traces for the
q q_tau position kernel. Compactness of the retained endpoints
provides the trace-class sandwich; all displacement bounds follow
from the literal kernel coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem boundedSymbols_endpoint_product_norm_le (β : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e ξ η : Point d) :
    ‖l.symbol ξ‖ * ‖u.symbol η‖ ≤
      (l.bound : ℝ) * u.bound * frozenPolynomialOverlap β 0 t e (η - ξ) ξ := by
  by_cases hξ : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t ξ
  · by_cases hη : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t η
    · have hmem : ξ ∈ frozenSupportIntersection β t (η - ξ) := by
        change 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t ξ ∧
          0 ≤ frozenXSymbol β ((d : ℝ) / 2) t (ξ + (η - ξ))
        simpa only [add_sub_cancel] using And.intro hξ hη
      rw [frozenPolynomialOverlap, indicator_of_mem hmem, pow_zero, mul_one]
      exact mul_le_mul (l.norm_le ξ) (u.norm_le η) (norm_nonneg _) l.bound.coe_nonneg
    · rw [hu η (lt_of_not_ge hη), norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg l.bound.coe_nonneg u.bound.coe_nonneg)
        (frozenPolynomialOverlap_nonneg β 0 t e (η - ξ) ξ)
  · rw [hl ξ (lt_of_not_ge hξ), norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg l.bound.coe_nonneg u.bound.coe_nonneg)
      (frozenPolynomialOverlap_nonneg β 0 t e (η - ξ) ξ)

theorem frozenSupported_memLp (β : ℝ≥0) (t : ℝ) (l : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0) :
    MemLp l.symbol 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm l.measurable.aestronglyMeasurable).mpr
  apply boundedSymbol_norm_sq_integrable_of_support l (frozenFrequencyRadius β ((d : ℝ) / 2) t)
  intro ξ hξ
  apply hl
  apply frozenXSymbol_neg_outside β ((d : ℝ) / 2) t
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ

theorem dampedSquareSandwich_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    IsTraceClass (dampedSquareSandwich Ω β t hτ l u) ∧
      operatorTrace (dampedSquareSandwich Ω β t hτ l u) = 0 := by
  have hlc : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.conjugate.symbol ξ = 0 := by
    intro ξ hξ
    change (starRingEnd ℂ) (l.symbol ξ) = 0
    rw [hl ξ hξ, map_zero]
  have hA := dampedPositionSandwich_trace_zero Ω hfinite hτ l.conjugate u
    (frozenSupported_memLp β t l.conjugate hlc) (frozenSupported_memLp β t u hu)
  have he : l.conjugate.conjugate.operator volume = l.operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    exact starRingEnd_self_apply _
  rw [he] at hA
  rw [dampedSquareSandwich, momentumDoubleCommutator_sandwich]
  exact momentumDoubleCommutator_trace_zero _ hA.1

theorem dampedSquare_projection_trace_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (hA : IsHilbertSchmidt (dampedSquareSandwich Ω β t hτ l u)) :
    IsTraceClass (positionProjection Ω * dampedSquareSandwich Ω β t hτ l u) ∧
      operatorTrace (positionProjection Ω * dampedSquareSandwich Ω β t hτ l u) =
        ∫ z : Point d × Point d,
          ⟪positionKernel Ω z.1 z.2, dampedSquareKernel Ω τ l u z.1 z.2⟫_ℂ
            ∂volume.prod volume := by
  let R := frozenFrequencyRadius β ((d : ℝ) / 2) t
  let m : BoundedSymbol (Point d) := frequencyBallSymbol R
  let A := dampedSquareSandwich Ω β t hτ l u
  have hls : ∀ ξ, (R : ℝ) < ‖ξ‖ → l.symbol ξ = 0 := by
    intro ξ hξ
    exact hl ξ (frozenXSymbol_neg_outside β ((d : ℝ) / 2) t ξ hξ)
  have hB := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (frequencyBallSymbol_norm_sq_integrable R)
  have hK : Measurable (fun z : Point d × Point d =>
      m.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hB hA
    (localizedMultiplierRow Ω hfinite m) (dampedSquareRow Ω hfinite β t hτ l u)
    _ _ (localizedMultiplier_rows Ω hfinite m)
    (dampedSquareSandwich_rows Ω hfinite β t hτ l u)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (dampedSquareRow_conj_kernel Ω hfinite β t hτ l u hl hu) hK
    (measurable_dampedSquareKernel Ω hfinite τ l u)
  have hpair := kernel_pairing_integrable hB hA
    (localizedMultiplierRow Ω hfinite m) (dampedSquareRow Ω hfinite β t hτ l u)
    _ _ (localizedMultiplier_rows Ω hfinite m)
    (dampedSquareSandwich_rows Ω hfinite β t hτ l u)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (dampedSquareRow_conj_kernel Ω hfinite β t hτ l u hl hu) hK
    (measurable_dampedSquareKernel Ω hfinite τ l u)
  have hinner (ξ η : Point d) :
      ⟪m.symbol ξ * positionKernel Ω ξ η, dampedSquareKernel Ω τ l u ξ η⟫_ℂ =
        ⟪positionKernel Ω ξ η, dampedSquareKernel Ω τ l u ξ η⟫_ℂ := by
    simp only [RCLike.inner_apply, map_mul, dampedSquareKernel]
    calc
      _ = ((starRingEnd ℂ) (m.symbol ξ) * l.symbol ξ) *
          ((starRingEnd ℂ) (positionKernel Ω ξ η) *
            ((momentumLength (η - ξ) ^ 2 : ℂ) *
              ((dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
                positionKernel Ω ξ η)) * u.symbol η) := by ring
      _ = _ := by rw [frequencyBallSymbol_mul_supported R l hls ξ]; ring
  have hmA : m.operator volume * A = A := by
    change m.operator volume * (l.operator volume * momentumDoubleCommutator _ _ *
      u.operator volume) = _
    rw [← mul_assoc, ← mul_assoc, frequencyBallMultiplier_mul_supported R l hls]
    rfl
  have hprod : (m.operator volume * positionProjection Ω).adjoint * A =
      positionProjection Ω * A :=
    localized_adjoint_product (frequencyBallSymbol_selfAdjoint R)
      (positionProjection_selfAdjoint Ω) hmA
  rw [hprod] at htrace
  simp_rw [hinner] at htrace hpair
  exact ⟨htrace.1, htrace.2.trans (integral_prod _ hpair).symm⟩

theorem dampedSquare_pairing_norm_le (Ω : Opens (Point d)) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e ξ η : Point d) :
    ‖⟪positionKernel Ω ξ η, dampedSquareKernel Ω τ l u ξ η⟫_ℂ‖ ≤
      (l.bound : ℝ) * u.bound * (frozenPolynomialOverlap β 0 t e (η - ξ) ξ *
        momentumLength (η - ξ) ^ 4 * ‖positionKernel Ω ξ η‖ ^ 2) := by
  have he : momentumLength (ξ - η) = momentumLength (η - ξ) := by
    unfold momentumLength
    rw [norm_sub_rev]
  have hτr : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hq := dampedDisplacement_nonneg hτr (sq_nonneg (momentumLength (η - ξ)))
  have hqle : momentumLength (η - ξ) ^ 2 *
      dampedDisplacement τ (momentumLength (η - ξ) ^ 2) ≤ momentumLength (η - ξ) ^ 4 :=
    (mul_le_mul_of_nonneg_left (dampedDisplacement_le hτr _)
      (sq_nonneg _)).trans_eq (by ring)
  have hw := boundedSymbols_endpoint_product_norm_le β t l u hl hu e ξ η
  calc
    _ ≤ ‖positionKernel Ω ξ η‖ * ‖dampedSquareKernel Ω τ l u ξ η‖ :=
      norm_inner_le_norm _ _
    _ = (‖l.symbol ξ‖ * ‖u.symbol η‖) *
        (momentumLength (η - ξ) ^ 2 * dampedDisplacement τ
          (momentumLength (η - ξ) ^ 2)) * ‖positionKernel Ω ξ η‖ ^ 2 := by
      simp only [dampedSquareKernel, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, he, abs_of_nonneg hq, sq_abs]
      ring
    _ ≤ ((l.bound : ℝ) * u.bound * frozenPolynomialOverlap β 0 t e (η - ξ) ξ) *
        momentumLength (η - ξ) ^ 4 * ‖positionKernel Ω ξ η‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw hqle (mul_nonneg (sq_nonneg _) hq)
        (mul_nonneg (mul_nonneg l.bound.coe_nonneg u.bound.coe_nonneg)
          (frozenPolynomialOverlap_nonneg β 0 t e (η - ξ) ξ))) (sq_nonneg _)
    _ = _ := by ring

theorem dampedSquare_projection_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (β : ℝ≥0) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    IsTraceClass (positionProjection Ω * dampedSquareSandwich Ω β t hτ l u) ∧
      ‖operatorTrace (positionProjection Ω * dampedSquareSandwich Ω β t hτ l u)‖ ≤
        ((l.bound : ℝ) * u.bound * frozenOverlapMassBound β 0 T *
          displacementGaussianHeatConstant (fullWeightExponent β / 32) 2) *
            relativeHeatMass Ω hfinite := by
  have hA := (dampedSquareSandwich_heat_le Ω hfinite hpos hd β ht htT hp hτ l u hl hu).trans_lt
    ENNReal.ofReal_lt_top
  have htrace := dampedSquare_projection_trace_kernel Ω hfinite β t hτ l u hl hu hA
  refine ⟨htrace.1, ?_⟩
  rw [htrace.2]
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hm : Measurable (fun z : Point d × Point d => ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, dampedSquareKernel Ω τ l u z.1 z.2⟫_ℂ‖) :=
    ENNReal.measurable_ofReal.comp
    (((measurable_positionKernel_joint Ω hfinite).inner
      (measurable_dampedSquareKernel Ω hfinite τ l u)).norm)
  have hlin : (∫⁻ z : Point d × Point d, ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, dampedSquareKernel Ω τ l u z.1 z.2⟫_ℂ‖
        ∂volume.prod volume) ≤
      ENNReal.ofReal ((l.bound : ℝ) * u.bound) * frozenPositionKernelSq Ω β 0 2 t e := by
    rw [lintegral_prod _ hm.aemeasurable]
    unfold frozenPositionKernelSq
    simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ξ
    apply lintegral_mono
    intro η
    dsimp only
    rw [← ENNReal.ofReal_mul (mul_nonneg l.bound.coe_nonneg u.bound.coe_nonneg)]
    exact ENNReal.ofReal_le_ofReal (dampedSquare_pairing_norm_le Ω β t hτ l u hl hu e ξ η)
  have hlin := hlin.trans (mul_le_mul' (le_refl _) (frozenPositionKernelSq_heat_le Ω hfinite
    hpos hd β 0 (by norm_num : 1 ≤ 2) ht htT hp e he))
  rw [← ENNReal.ofReal_mul (mul_nonneg l.bound.coe_nonneg u.bound.coe_nonneg)] at hlin
  have hn : 0 ≤ ((l.bound : ℝ) * u.bound * frozenOverlapMassBound β 0 T *
      displacementGaussianHeatConstant (fullWeightExponent β / 32) 2) *
        relativeHeatMass Ω hfinite :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg l.bound.coe_nonneg u.bound.coe_nonneg)
      (frozenOverlapMassBound_nonneg β 0 T)) (displacementGaussianHeatConstant_pos _ _).le)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)
  apply (norm_integral_le_lintegral_norm _).trans
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hlin.trans_eq (by congr 1; unfold relativeHeatMass; ring))).trans_eq
      (ENNReal.toReal_ofReal hn)

end HighDimensionalNeumannPolya
