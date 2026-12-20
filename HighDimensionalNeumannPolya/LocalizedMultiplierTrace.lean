module

public import HighDimensionalNeumannPolya.BlockLinearTrace

/-!
Actual position-localized multipliers are Hilbert--Schmidt whenever
their scalar symbols are square integrable. Compact shell support
proves this for the free numerator and for a test vanishing at zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem norm_positionRow_sq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    ‖positionRow Ω hfinite ξ‖ ^ 2 = domainVolume (Ω : Set (Point d)) := by
  rw [positionRow, Lp.norm_fourier_eq, positionRowSpatial,
    (translationPhaseSymbol ξ).norm_operator_apply_of_unit volume
      (fun y => norm_translationPhase ξ y), norm_domainIndicator_sq]

theorem positionLocalizedMultiplier_hilbertSchmidtSq_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d)) :
    hilbertSchmidtSq (m.operator volume * positionProjection Ω) =
      ENNReal.ofReal (domainVolume (Ω : Set (Point d))) *
        ∫⁻ ξ : Point d, ENNReal.ofReal (‖m.symbol ξ‖ ^ 2) := by
  let r : Point d → FreeL2 d := fun ξ =>
    (starRingEnd ℂ) (m.symbol ξ) • positionRow Ω hfinite ξ
  have hr (u : FreeL2 d) :
      (m.operator volume * positionProjection Ω) u =ᵐ[volume] fun ξ => ⟪r ξ, u⟫_ℂ := by
    filter_upwards [m.operator_coeFn volume (positionProjection Ω u),
      positionProjection_rows Ω hfinite u] with ξ hm hp
    change m.operator volume (positionProjection Ω u) ξ = _
    rw [hm, hp]
    simp only [r, inner_smul_left, starRingEnd_self_apply]
  rw [hilbertSchmidtSq_eq_lintegral_rows _ r hr]
  have he (ξ : Point d) : ENNReal.ofReal (‖r ξ‖ ^ 2) =
      ENNReal.ofReal (domainVolume (Ω : Set (Point d))) *
        ENNReal.ofReal (‖m.symbol ξ‖ ^ 2) := by
    dsimp only [r]
    rw [norm_smul, Complex.norm_conj, mul_pow, norm_positionRow_sq Ω hfinite]
    rw [mul_comm]
    exact ENNReal.ofReal_mul
      (show 0 ≤ domainVolume (Ω : Set (Point d)) from ENNReal.toReal_nonneg)
  simp_rw [he]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem positionLocalizedMultiplier_isHilbertSchmidt
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d)) (hi : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2)) :
    IsHilbertSchmidt (m.operator volume * positionProjection Ω) := by
  rw [IsHilbertSchmidt, positionLocalizedMultiplier_hilbertSchmidtSq_eq Ω hfinite m,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun ξ => sq_nonneg ‖m.symbol ξ‖)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem boundedSymbol_norm_sq_integrable_of_support
    (m : BoundedSymbol (Point d)) (R : ℝ)
    (hz : ∀ ξ, ξ ∉ Metric.closedBall 0 R → m.symbol ξ = 0) :
    Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2) := by
  let K : Set (Point d) := Metric.closedBall 0 R
  have hi : Integrable (K.indicator (fun _ => (m.bound : ℝ) ^ 2)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  apply hi.mono'
  · exact (m.measurable.norm.pow_const 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hξ : ξ ∈ K
      · rw [indicator_of_mem hξ]
        exact pow_le_pow_left₀ (norm_nonneg _) (m.norm_le ξ) 2
      · rw [hz ξ hξ, norm_zero, zero_pow (by decide : 2 ≠ 0), indicator_of_notMem hξ]

theorem shellProfileSymbol_norm_sq_integrable {k : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds k C M) (hk : Measurable k) (t : ℝ) :
    Integrable (fun ξ => ‖(shellProfileSymbol (d := d) k C M h hk t).symbol ξ‖ ^ 2) := by
  apply boundedSymbol_norm_sq_integrable_of_support _ (shellSupportRadius d t)
  intro ξ hξ
  have hx : shellX d t ξ ≤ 0 :=
    le_of_not_gt (fun hx => hξ (shellX_pos_mem_closedBall d t ξ hx))
  simp only [shellProfileSymbol, h.zero _ hx, Complex.ofReal_zero]

theorem shellTestSymbol_norm_sq_integrable {g : ℝ → ℂ} (hg : Measurable g)
    (hg₀ : g 0 = 0) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    Integrable (fun ξ => ‖(shellTestSymbol (d := d) g hg b hgb h hk t).symbol ξ‖ ^ 2) := by
  apply boundedSymbol_norm_sq_integrable_of_support _ (shellSupportRadius d t)
  intro ξ hξ
  have hx : shellX d t ξ ≤ 0 :=
    le_of_not_gt (fun hx => hξ (shellX_pos_mem_closedBall d t ξ hx))
  change g (edgeProfile k .numerator (shellX d t ξ)) = 0
  rw [(h.profiles .numerator).zero _ hx, hg₀]

theorem shellBlockFree_mul_projection_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsHilbertSchmidt (shellBlockFree h hk t * positionBlockProjection Ω) := by
  rw [shellBlockFree, positionBlockProjection, blockOperator_mul]
  simp only [mul_zero, zero_mul, add_zero]
  apply (blockOperator_hilbertSchmidtSq_le _ _ _ _).trans_lt
  simp only [hilbertSchmidtSq_zero, add_zero]
  apply ENNReal.mul_lt_top (by norm_num)
  exact positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite _
    (shellProfileSymbol_norm_sq_integrable (h.profiles .numerator) (by
      unfold edgeProfile; fun_prop) t)

theorem shellBlockTest_mul_projection_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {g : ℝ → ℂ} (hg : Continuous g) (hg₀ : g 0 = 0)
    (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsHilbertSchmidt (cfc (fun z : ℂ => g z.re) (shellBlockFree h hk t) *
      positionBlockProjection Ω) := by
  rw [shellBlockFree_cfc hg hg₀ b hgb, positionBlockProjection, blockOperator_mul]
  simp only [mul_zero, zero_mul, add_zero]
  apply (blockOperator_hilbertSchmidtSq_le _ _ _ _).trans_lt
  simp only [hilbertSchmidtSq_zero, add_zero]
  apply ENNReal.mul_lt_top (by norm_num)
  exact positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite _
    (shellTestSymbol_norm_sq_integrable hg.measurable hg₀ b hgb h hk t)

end HighDimensionalNeumannPolya
