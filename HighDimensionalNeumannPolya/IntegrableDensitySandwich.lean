module

public import HighDimensionalNeumannPolya.NonnegativeDensityTrace
public import HighDimensionalNeumannPolya.HilbertSchmidtNorm

/-!
An arbitrary complex integrable bounded spatial coefficient has an
actual Hilbert--Schmidt factorization. This proves its Fourier
sandwich trace and the dimension-free L¹ times endpoint L² bound.
The coefficient may have unbounded spatial support and either sign.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def densityAbsoluteRoot (q : BoundedSymbol (Point d)) : BoundedSymbol (Point d) where
  symbol x := (Real.sqrt ‖q.symbol x‖ : ℂ)
  measurable := Complex.measurable_ofReal.comp (q.measurable.norm.sqrt)
  bound := ⟨Real.sqrt q.bound, Real.sqrt_nonneg _⟩
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (q.norm_le x)

def densityPhaseRoot (q : BoundedSymbol (Point d)) : BoundedSymbol (Point d) where
  symbol x := q.symbol x / (Real.sqrt ‖q.symbol x‖ : ℂ)
  measurable := q.measurable.div (Complex.measurable_ofReal.comp (q.measurable.norm.sqrt))
  bound := ⟨Real.sqrt q.bound, Real.sqrt_nonneg _⟩
  norm_le x := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt]
    exact Real.sqrt_le_sqrt (q.norm_le x)

theorem densityAbsoluteRoot_norm_sq (q : BoundedSymbol (Point d)) (x : Point d) :
    ‖(densityAbsoluteRoot q).symbol x‖ ^ 2 = ‖q.symbol x‖ := by
  change ‖(Real.sqrt ‖q.symbol x‖ : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (norm_nonneg _)]

theorem densityPhaseRoot_norm_sq (q : BoundedSymbol (Point d)) (x : Point d) :
    ‖(densityPhaseRoot q).symbol x‖ ^ 2 = ‖q.symbol x‖ := by
  change ‖q.symbol x / (Real.sqrt ‖q.symbol x‖ : ℂ)‖ ^ 2 = _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt, Real.sq_sqrt (norm_nonneg _)]

theorem densityRoot_product (q : BoundedSymbol (Point d)) (x : Point d) :
    (starRingEnd ℂ) ((densityAbsoluteRoot q).symbol x) *
      (densityPhaseRoot q).symbol x = q.symbol x := by
  change (starRingEnd ℂ) (Real.sqrt ‖q.symbol x‖ : ℂ) *
    (q.symbol x / (Real.sqrt ‖q.symbol x‖ : ℂ)) = _
  rw [Complex.conj_ofReal]
  by_cases hx : q.symbol x = 0
  · simp only [hx, zero_div, mul_zero]
  · have hs : (Real.sqrt ‖q.symbol x‖ : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hx)).ne'
    field_simp

theorem densityRoots_memLp (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol) :
    MemLp (densityAbsoluteRoot q).symbol 2 volume ∧
      MemLp (densityPhaseRoot q).symbol 2 volume := by
  constructor
  · apply (memLp_two_iff_integrable_sq_norm
      (densityAbsoluteRoot q).measurable.aestronglyMeasurable).mpr
    simpa only [densityAbsoluteRoot_norm_sq] using hq.norm
  · apply (memLp_two_iff_integrable_sq_norm
      (densityPhaseRoot q).measurable.aestronglyMeasurable).mpr
    simpa only [densityPhaseRoot_norm_sq] using hq.norm

theorem mixedFourierFactor_hilbertSchmidtNorm (a m : BoundedSymbol (Point d))
    (ha : MemLp a.symbol 2 volume) (hm : MemLp m.symbol 2 volume) :
    hilbertSchmidtNorm (mixedFourierFactor a m) =
      Real.sqrt (∫ x, ‖a.symbol x‖ ^ 2) * Real.sqrt (∫ ξ, ‖m.symbol ξ‖ ^ 2) := by
  rw [hilbertSchmidtNorm, mixedFourierFactor_hilbertSchmidtSq_eq a m hm,
    ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha)
      (Eventually.of_forall fun x => sq_nonneg ‖a.symbol x‖),
    ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
      (Eventually.of_forall fun x => sq_nonneg ‖m.symbol x‖),
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg ‖a.symbol x‖),
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg ‖m.symbol x‖),
    Real.sqrt_mul (integral_nonneg fun x => sq_nonneg ‖a.symbol x‖)]

theorem integrableDensity_fourierSandwich_trace_and_norm
    (q m n : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hm : MemLp m.symbol 2 volume) (hn : MemLp n.symbol 2 volume) :
    let A := m.conjugate.operator volume * fourierConjugateSymbol q * n.operator volume
    IsTraceClass A ∧
      operatorTrace A = (∫ x, q.symbol x) *
        ∫ ξ, (starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ ∧
      traceNorm A ≤ Real.sqrt (∫ ξ, ‖m.symbol ξ‖ ^ 2) *
        Real.sqrt (∫ ξ, ‖n.symbol ξ‖ ^ 2) * ∫ x, ‖q.symbol x‖ := by
  obtain ⟨ha, hb⟩ := densityRoots_memLp q hq
  have hA := mixedFourierFactor_isHilbertSchmidt (densityAbsoluteRoot q) m ha hm
  have hB := mixedFourierFactor_isHilbertSchmidt (densityPhaseRoot q) n hb hn
  have ht := mixedFourierFactor_pairing_trace (densityAbsoluteRoot q)
    (densityPhaseRoot q) m n ha hb hm hn
  have hnorm := traceNorm_hilbertSchmidt_mul_le hA.adjoint hB
  have hprod := mixedFourierFactor_adjoint_product (densityAbsoluteRoot q)
    (densityPhaseRoot q) m n q (densityRoot_product q)
  change (mixedFourierFactor (densityAbsoluteRoot q) m).adjoint *
    mixedFourierFactor (densityPhaseRoot q) n =
      m.conjugate.operator volume * fourierConjugateSymbol q * n.operator volume at hprod
  rw [hprod] at ht hnorm
  simp only [densityRoot_product] at ht
  refine ⟨ht.1, ht.2, hnorm.trans_eq ?_⟩
  rw [hilbertSchmidtNorm_adjoint,
    mixedFourierFactor_hilbertSchmidtNorm _ _ ha hm,
    mixedFourierFactor_hilbertSchmidtNorm _ _ hb hn]
  simp only [densityAbsoluteRoot_norm_sq, densityPhaseRoot_norm_sq]
  have hs := Real.sq_sqrt (integral_nonneg (μ := volume) fun x => norm_nonneg (q.symbol x))
  calc
    _ = (Real.sqrt (∫ x, ‖q.symbol x‖) ^ 2) *
      (Real.sqrt (∫ ξ, ‖m.symbol ξ‖ ^ 2) * Real.sqrt (∫ ξ, ‖n.symbol ξ‖ ^ 2)) := by ring
    _ = _ := by rw [hs]; ring

theorem integrableBoundedSymbol_memLp (q : BoundedSymbol (Point d))
    (hq : Integrable q.symbol) : MemLp q.symbol 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm q.measurable.aestronglyMeasurable).mpr
  apply (hq.norm.const_mul (q.bound : ℝ)).mono'
    (q.measurable.norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (q.norm_le x) (norm_nonneg _)

theorem integrableDensity_actualSandwich_trace_and_norm
    (q l u : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hl : MemLp l.symbol 2 volume) (hu : MemLp u.symbol 2 volume) :
    let A := l.operator volume * fourierConjugateSymbol q * u.operator volume
    IsTraceClass A ∧ operatorTrace A = (∫ x, q.symbol x) * ∫ ξ, l.symbol ξ * u.symbol ξ ∧
      traceNorm A ≤ Real.sqrt (∫ ξ, ‖l.symbol ξ‖ ^ 2) *
        Real.sqrt (∫ ξ, ‖u.symbol ξ‖ ^ 2) * ∫ x, ‖q.symbol x‖ := by
  have hlc : MemLp l.conjugate.symbol 2 volume := hl.congr_norm
    l.conjugate.measurable.aestronglyMeasurable
    (Eventually.of_forall fun ξ => (Complex.norm_conj _).symm)
  have h := integrableDensity_fourierSandwich_trace_and_norm q l.conjugate u hq hlc hu
  have he : l.conjugate.conjugate.operator volume = l.operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun ξ => starRingEnd_self_apply _)
  simpa only [he, BoundedSymbol.conjugate, starRingEnd_self_apply, Complex.norm_conj] using h

private theorem localize_comp_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (F Q G N : H →L[ℂ] H) :
    F.comp (Q.comp (G.comp N)) = F.comp (Q.comp G) * N := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- The Fourier transform of a mixed factor is the spatial multiplier
localized on the right by the frequency multiplier. -/
theorem fourier_mixedFactor_eq (q n : BoundedSymbol (Point d)) :
    (fourierCLM ℂ (FreeL2 d)).comp (mixedFourierFactor q n) =
      fourierConjugateSymbol q * n.operator volume :=
  localize_comp_eq (fourierCLM ℂ (FreeL2 d)) (q.operator volume)
    (fourierInvCLM ℂ (FreeL2 d)) (n.operator volume)

theorem fourierDensity_rightLocalized_isHilbertSchmidt
    (q n : BoundedSymbol (Point d)) (hq : MemLp q.symbol 2 volume)
    (hn : MemLp n.symbol 2 volume) :
    IsHilbertSchmidt (fourierConjugateSymbol q * n.operator volume) := by
  rw [← fourier_mixedFactor_eq]
  exact (mixedFourierFactor_isHilbertSchmidt q n hq hn).comp_left
    (fourierCLM ℂ (FreeL2 d))

theorem fourierDensity_selfAdjoint (q : BoundedSymbol (Point d))
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) :
    IsSelfAdjoint (fourierConjugateSymbol q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hq := (q.operator_selfAdjoint volume hreal).isSymmetric
  change ⟪fourierConjugateSymbol q f, g⟫_ℂ = ⟪f, fourierConjugateSymbol q g⟫_ℂ
  rw [fourierConjugateSymbol_apply, fourierConjugateSymbol_apply]
  calc
    _ = ⟪q.operator volume (𝓕⁻ f), 𝓕⁻ g⟫_ℂ := by
      rw [← Lp.inner_fourier_eq (q.operator volume (𝓕⁻ f)) (𝓕⁻ g), fourier_fourierInv_eq]
    _ = ⟪𝓕⁻ f, q.operator volume (𝓕⁻ g)⟫_ℂ := hq _ _
    _ = _ := by
      rw [← Lp.inner_fourier_eq (𝓕⁻ f) (q.operator volume (𝓕⁻ g)), fourier_fourierInv_eq]

end HighDimensionalNeumannPolya
