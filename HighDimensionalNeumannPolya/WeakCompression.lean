module

public import HighDimensionalNeumannPolya.AppendedLink
public import HighDimensionalNeumannPolya.NormRankCut

/-! Common bounds for one signed row. The test function is a smooth
majorant for the absolute spectral tail. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P]
  {H K J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

structure WeakCompression (μ : Measure P) (A : P → H →L[ℂ] H) (u : ℝ) : Prop where
  measurable : Measurable A
  self : ∀ x, IsSelfAdjoint (A x)
  budget : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ K] (C : K →L[ℂ] H) (a : ℝ), 0 < a →
      (∫ x, stripTrace (compressedResolvent (A x) C) a ∂μ) ≤ u * a * hilbertSchmidtNorm C^2

variable {μ : Measure P} [IsFiniteMeasure μ] {A : P → H →L[ℂ] H} {u T : ℝ}

theorem WeakCompression.integrable (h : WeakCompression μ A u)
    (C : K →L[ℂ] H) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => stripTrace (compressedResolvent (A x) C) a) μ := by
  simpa only [one_mul] using integrable_stripTrace μ h.measurable h.self C
    (integrable_const (1:ℝ)) ha.le

theorem WeakCompression.cut (h : WeakCompression μ A u) (C : K →L[ℂ] H) (hT : 0 < T) :
    ∃ w : P → ℝ, Integrable w μ ∧ (∫ x, w x ∂μ) ≤ 2*u*T⁻¹*hilbertSchmidtNorm C^2 ∧
      ∀ x, NormRankCut (compressedResolvent (A x) C) T (w x) := by
  refine ⟨_, (h.integrable C (inv_pos.mpr hT)).const_mul 2, ?_, ?_⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.budget K C _ (inv_pos.mpr hT))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · intro x
    have hx := compressedResolvent_selfAdjoint (h.self x) C
    exact (normRankCut_spectral hx hT.le).mono le_rfl
      (finiteAbsoluteSpectralCount_le_twice_positiveTrace hx hT)

set_option maxHeartbeats 800000 in
theorem WeakCompression.block_cut (h : WeakCompression μ A u) (C : K →L[ℂ] H)
    (R : J →L[ℂ] H) (hT : 0 < T) :
    ∃ w : P → ℝ, Integrable w μ ∧ (∫ x, w x ∂μ) ≤
      2*u*T⁻¹*(hilbertSchmidtNorm C^2 + hilbertSchmidtNorm R^2) ∧
      ∀ x, NormRankCut (inverseBlock (A x) C R) T (w x) := by
  obtain ⟨w, hi, hb, hh⟩ := h.cut (finiteAppendColumns C R) hT
  rw [append_hs] at hb
  refine ⟨w,hi,hb,fun x => ?_⟩
  rw [inverseBlock_eq]
  have hc := (NormRankCut.exact (WithLp.fstL 2 ℂ K J) fstL_contraction).comp
    ((hh x).comp (NormRankCut.exact (WithLp.sndL 2 ℂ K J).adjoint
      (adjoint_contraction sndL_contraction)))
  simpa only [one_mul,mul_one,zero_add,add_zero] using hc

theorem capNorm_weak_product {L : K →L[ℂ] K} {M : J →L[ℂ] J}
    (hL : IsSelfAdjoint L) (hM : IsSelfAdjoint M) {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1) :
    capNorm (L.comp (U.comp M)) ≤ 6 * (stripTrace L 1 + stripTrace M 1) := by
  apply (capNorm_truncated_link hL hM U zero_lt_one).trans
  have hx := truncated_hs_le hL zero_lt_one
  have hy := truncated_hs_le hM zero_lt_one
  have hz := hilbertSchmidtNorm_comp_left_le
    (isHilbertSchmidt_of_finiteDimensional_domain (finiteSpectralTruncation M hM 1)) U
  have hl := (traceNorm_comp_hilbert (finiteSpectralTruncation L hL 1) _).trans
    (mul_le_mul_of_nonneg_left (hz.trans
      (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) hu)) (hilbertSchmidtNorm_nonneg _))
  simp only [inv_one, one_pow, mul_one] at hx hy ⊢
  nlinarith only [hx,hy,hl,sq_nonneg (hilbertSchmidtNorm (finiteSpectralTruncation L hL 1) -
    hilbertSchmidtNorm (finiteSpectralTruncation M hM 1)),
    stripTrace_nonneg hL zero_le_one,stripTrace_nonneg hM zero_le_one]

end HighDimensionalNeumannPolya
