module

public import HighDimensionalNeumannPolya.AverageCap

/-! Truncating both outside factors simultaneously pays each rank
once, without a loss from the norm of the other factor. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P] {μ : Measure P}
  {H K J G : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] [FiniteDimensional ℂ G]
  {A : P → H →L[ℂ] K} {L : P → K →L[ℂ] J} {R : P → G →L[ℂ] H} {T a b c : ℝ}

theorem AverageCap.sandwich (h : AverageCap μ A a) (k : AverageCut μ L T b)
    (j : AverageCut μ R T c) (ht : 1 ≤ T) :
    AverageCap μ (fun x => (L x).comp ((A x).comp (R x))) (b+c+T^2*a) := by
  obtain ⟨w,hi,hu,hh⟩ := h
  obtain ⟨z,hj,hv,hk⟩ := k
  obtain ⟨v,ht',hw,hj'⟩ := j
  refine ⟨_,(hj.add ht').add (hi.const_mul (T^2)),?_,?_⟩
  · rw [integral_add' (hj.add ht') (hi.const_mul _),integral_add' hj ht', integral_const_mul]
    exact add_le_add (add_le_add hv hw) (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  filter_upwards [hh,hk,hj'] with x hx hy hr
  obtain ⟨Y,hn,he⟩ := hy
  obtain ⟨Z,hm,hf⟩ := hr
  have heq : (L x).comp ((A x).comp (R x)) =
      (L x-Y).comp ((A x).comp (R x)) + (Y.comp (A x)).comp (R x-Z) +
      Y.comp ((A x).comp Z) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    abel
  rw [heq]
  refine (capNorm_add_le _ _).trans (add_le_add ((capNorm_add_le _ _).trans (add_le_add
    ((capNorm_le_rank _).trans ((realRank_comp_le_left _ _).trans he))
    ((capNorm_le_rank _).trans ((realRank_comp_le_right _ _).trans hf)))) ?_)
  have hp := zero_le_one.trans ht
  dsimp only
  rw [sq,mul_assoc]
  exact (capNorm_comp_left _ _ ht hn).trans (mul_le_mul_of_nonneg_left
    ((capNorm_comp_right _ _ ht hm).trans (mul_le_mul_of_nonneg_left hx hp)) hp)

end HighDimensionalNeumannPolya
