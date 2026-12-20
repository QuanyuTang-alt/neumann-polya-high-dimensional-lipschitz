module

public import HighDimensionalNeumannPolya.DoubleTruncation

/-! Integration at reciprocal cutoffs. The cost of each single trace is
linear in the reciprocal parameter, the pair cost is quadratic. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type*} [MeasurableSpace P] {K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

theorem integrable_capNorm {μ : Measure P} {ρ : P → ℝ} (hi : Integrable ρ μ)
    {Y : P → J →L[ℂ] K} (hy : Measurable Y) :
    Integrable (fun p => ρ p * capNorm (Y p)) μ := by
  have hm := capNorm_continuous.measurable.comp hy
  refine (hi.norm.mul_const (Module.finrank ℂ K : ℝ)).mono'
    (hi.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Real.norm_of_nonneg (capNorm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (capNorm_le_dim _) (norm_nonneg _)

omit [CompleteSpace K] [CompleteSpace J] [FiniteDimensional ℂ K] in
theorem measurable_link {L : P → K →L[ℂ] K} {M : P → J →L[ℂ] J}
    (hl : Measurable L) (hm : Measurable M) (U : J →L[ℂ] K) :
    Measurable (fun p => (L p).comp (U.comp (M p))) :=
  (show Continuous (fun p : (K →L[ℂ] K) × (J →L[ℂ] J) =>
    p.1.comp (U.comp p.2)) by fun_prop).measurable.comp (hl.prodMk hm)

theorem integrated_double_cut (μ : Measure P) {ρ : P → ℝ} (hi : Integrable ρ μ)
    (hp : ∀ p, 0 ≤ ρ p)
    {L : P → K →L[ℂ] K} {M : P → J →L[ℂ] J} (hl : Measurable L) (hm : Measurable M)
    (hL : ∀ p, IsSelfAdjoint (L p)) (hM : ∀ p, IsSelfAdjoint (M p))
    {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1)
    {X Y : ℝ}
    (hs : ∀ a : ℝ, 0 < a →
      Integrable (fun p => ρ p * (stripTrace (L p) a + stripTrace (M p) a)) μ ∧
      (∫ p, ρ p * (stripTrace (L p) a + stripTrace (M p) a) ∂μ) ≤ X * a)
    (hb : ∀ a : ℝ, 0 < a →
      Integrable (fun p => ρ p * stripPair (L p) (M p) U a) μ ∧
      (∫ p, ρ p * stripPair (L p) (M p) U a ∂μ) ≤ Y * a ^ 2)
    {T : ℝ} (hT : 0 < T) :
    (∫ p, ρ p * capNorm ((L p).comp (U.comp (M p))) ∂μ) ≤
      8 * T⁻¹ * X + 64 * T^4 * Y := by
  obtain ⟨hi₁, h₁⟩ := hs T⁻¹ (by positivity)
  obtain ⟨hi₂, h₂⟩ := hs T hT
  obtain ⟨hi₃, h₃⟩ := hb T⁻¹ (by positivity)
  have hi₁' := hi₁.const_mul 2
  have hi₂' := hi₂.const_mul (6*T⁻¹^2)
  have hi₃' := hi₃.const_mul (64*T^4*T^2)
  have hmono := integral_mono (integrable_capNorm hi (measurable_link hl hm U))
    ((hi₁'.add hi₂').add hi₃') (fun p => by
      have hh := capNorm_double_truncation (hL p) (hM p) hu hT (inv_pos.mpr hT)
      rw [inv_inv] at hh
      simp only [Pi.add_apply]
      exact (mul_le_mul_of_nonneg_left hh (hp p)).trans_eq (by ring))
  refine hmono.trans ?_
  rw [integral_add' (hi₁'.add hi₂') hi₃', integral_add' hi₁' hi₂',
    integral_const_mul, integral_const_mul, integral_const_mul]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 6 * T⁻¹ ^ 2)))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 64 * T ^ 4 * T ^ 2))).trans_eq ?_
  field_simp
  ring

end HighDimensionalNeumannPolya
