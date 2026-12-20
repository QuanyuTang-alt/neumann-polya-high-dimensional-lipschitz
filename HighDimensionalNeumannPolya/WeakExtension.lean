module

public import HighDimensionalNeumannPolya.StripPerturbation

/-! Stability under adding a uniformly bounded inverse. In this
form the embedding of the signed subspace can be rectangular. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P] {H K G : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
  {μ : Measure P} [IsProbabilityMeasure μ]
  {A : P → H →L[ℂ] H} {B : P → G →L[ℂ] G} {v w : ℝ}

theorem compressed_trace_sub_bound (C : K →L[ℂ] H) (L : H →L[ℂ] G)
    (X : H →L[ℂ] H) (Y : G →L[ℂ] G)
    (hr : ‖Ring.inverse X - L.adjoint.comp ((Ring.inverse Y).comp L)‖ ≤ w) :
    traceNorm (compressedResolvent X C - compressedResolvent Y (L.comp C)) ≤
      w * hilbertSchmidtNorm C ^ 2 := by
  let D := Ring.inverse X - L.adjoint.comp ((Ring.inverse Y).comp L)
  have he : compressedResolvent X C - compressedResolvent Y (L.comp C) =
      C.adjoint.comp (D.comp C) := by
    simp only [compressedResolvent,ContinuousLinearMap.adjoint_comp,D,
      ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_assoc]
  rw [he]
  have h := (hilbertSchmidtNorm_comp_left_le
    (isHilbertSchmidt_of_finiteDimensional_domain C) D).trans
    (mul_le_mul_of_nonneg_right hr (hilbertSchmidtNorm_nonneg _))
  refine (traceNorm_comp_hilbert _ _).trans
    ((mul_le_mul_of_nonneg_left h (hilbertSchmidtNorm_nonneg _)).trans_eq ?_)
  rw [hilbertSchmidtNorm_adjoint]
  ring

theorem WeakCompression.extend (h : WeakCompression μ B v) (hv : 0 ≤ v)
    (hm : Measurable A) (hs : ∀ x, IsSelfAdjoint (A x))
    {L : H →L[ℂ] G} (hl : ‖L‖ ≤ 1)
    (hr : ∀ᵐ x ∂μ, ‖Ring.inverse (A x) - L.adjoint.comp ((Ring.inverse (B x)).comp L)‖ ≤ w) :
    WeakCompression μ A (v+w) := by
  refine ⟨hm,hs,?_⟩
  intro J _ _ _ _ C a ha
  have hi : Integrable (fun x => stripTrace (compressedResolvent (A x) C) a) μ := by
    simpa only [one_mul] using integrable_stripTrace μ hm hs C (integrable_const (1:ℝ)) ha.le
  have hj := h.integrable (L.comp C) ha
  have hd := h.budget J (L.comp C) a ha
  have hh := (hilbertSchmidtNorm_comp_left_le (isHilbertSchmidt_of_finiteDimensional_domain C)
    L).trans (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) hl)
  have he := hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hh 2) (by positivity))
  have hb : (∫ x, stripTrace (compressedResolvent (A x) C) a -
      stripTrace (compressedResolvent (B x) (L.comp C)) a ∂μ) ≤
      ∫ _x, a * (w * hilbertSchmidtNorm C ^ 2) ∂μ := by
    apply integral_mono_ae (hi.sub hj) (integrable_const _)
    filter_upwards [hr] with x hx
    exact (stripTrace_sub_le (compressedResolvent_selfAdjoint (hs x) C)
      (compressedResolvent_selfAdjoint (h.self x) (L.comp C)) ha.le).trans
        (mul_le_mul_of_nonneg_left (compressed_trace_sub_bound C L _ _ hx) ha.le)
  rw [integral_sub hi hj,integral_const,probReal_univ,one_smul] at hb
  linarith only [he,hb]

end HighDimensionalNeumannPolya
