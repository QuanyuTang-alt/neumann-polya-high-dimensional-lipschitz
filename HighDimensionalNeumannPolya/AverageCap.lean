module

public import HighDimensionalNeumannPolya.AverageCut
public import HighDimensionalNeumannPolya.LinkMeasurability

/-! Real integrable majorants for capped traces. These inequalities are
stable under arbitrary finite sums and multiplication by weakly bounded
factors, without any independence assumptions. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P] {μ : Measure P}
  {H K J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
  {A B : P → H →L[ℂ] K} {T a b : ℝ}

def AverageCap (μ : Measure P) (A : P → H →L[ℂ] K) (a : ℝ) : Prop :=
  ∃ w : P → ℝ, Integrable w μ ∧ (∫ x, w x ∂μ) ≤ a ∧ ∀ᵐ x ∂μ, capNorm (A x) ≤ w x

theorem AverageCap.of_integral [IsFiniteMeasure μ] (hm : Measurable A)
    (h : (∫ x, capNorm (A x) ∂μ) ≤ a) : AverageCap μ A a :=
  ⟨_,integrable_cap hm,h,Eventually.of_forall fun _ => le_rfl⟩

omit [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
theorem AverageCap.mono (h : AverageCap μ A a) (ha : a ≤ b) : AverageCap μ A b := by
  obtain ⟨w,hi,hu,hh⟩ := h
  exact ⟨w,hi,hu.trans ha,hh⟩

omit [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
theorem AverageCap.congr (h : AverageCap μ A a) (he : A =ᵐ[μ] B) : AverageCap μ B a := by
  obtain ⟨w,hi,hu,hh⟩ := h
  refine ⟨w,hi,hu,?_⟩
  filter_upwards [hh,he] with x hx e
  rwa [← e]

omit [CompleteSpace H] in
theorem AverageCap.add (h : AverageCap μ A a) (k : AverageCap μ B b) :
    AverageCap μ (fun x => A x + B x) (a+b) := by
  obtain ⟨w,hi,hu,hh⟩ := h
  obtain ⟨z,hj,hv,hk⟩ := k
  refine ⟨_,hi.add hj,?_,?_⟩
  · rw [integral_add' hi hj]
    exact add_le_add hu hv
  · filter_upwards [hh,hk] with x hx hy
    exact (capNorm_add_le _ _).trans (add_le_add hx hy)

omit [CompleteSpace H] in
theorem AverageCap.sum {ι : Type} (s : Finset ι) (F : ι → P → H →L[ℂ] K)
    {u : ι → ℝ} (h : ∀ i ∈ s, AverageCap μ (F i) (u i)) :
    AverageCap μ (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, integrable_zero _ _ _, by simp, Eventually.of_forall fun _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem realRank_adjoint (C : H →L[ℂ] K) : realRank C.adjoint = realRank C := by
  unfold realRank
  exact congrArg Nat.cast (LinearMap.finrank_range_adjoint C.toLinearMap)

theorem AverageCut.adjoint (h : AverageCut μ A T a) :
    AverageCut μ (fun x => (A x).adjoint) T a := by
  obtain ⟨w,hi,hu,hh⟩ := h
  refine ⟨w,hi,hu,?_⟩
  filter_upwards [hh] with x hx
  obtain ⟨Y,hy,he⟩ := hx
  refine ⟨Y.adjoint,by rwa [ContinuousLinearMap.adjoint.norm_map],?_⟩
  rwa [← map_sub,realRank_adjoint]

omit [CompleteSpace H] in
theorem AverageCap.left {L : P → K →L[ℂ] J}
    (h : AverageCap μ A a) (k : AverageCut μ L T b) (ht : 1 ≤ T) :
    AverageCap μ (fun x => (L x).comp (A x)) (b+T*a) := by
  obtain ⟨w,hi,hu,hh⟩ := h
  obtain ⟨z,hj,hv,hk⟩ := k
  refine ⟨_,hj.add (hi.const_mul T),?_,?_⟩
  · rw [integral_add' hj (hi.const_mul T), integral_const_mul]
    exact add_le_add hv (mul_le_mul_of_nonneg_left hu (zero_le_one.trans ht))
  filter_upwards [hh,hk] with x hx hy
  obtain ⟨Y,hn,he⟩ := hy
  dsimp only [Pi.add_apply]
  rw [show (L x).comp (A x) = (L x-Y).comp (A x) + Y.comp (A x) by
    rw [ContinuousLinearMap.sub_comp,sub_add_cancel]]
  exact (capNorm_add_le _ _).trans (add_le_add
    ((capNorm_le_rank _).trans ((realRank_comp_le_left _ _).trans he))
    ((capNorm_comp_left _ _ ht hn).trans (mul_le_mul_of_nonneg_left hx (zero_le_one.trans ht))))

theorem AverageCap.right {R : P → J →L[ℂ] H}
    (h : AverageCap μ A a) (k : AverageCut μ R T b) (ht : 1 ≤ T) :
    AverageCap μ (fun x => (A x).comp (R x)) (b+T*a) := by
  obtain ⟨w,hi,hu,hh⟩ := h
  obtain ⟨z,hj,hv,hk⟩ := k
  refine ⟨_,hj.add (hi.const_mul T),?_,?_⟩
  · rw [integral_add' hj (hi.const_mul T), integral_const_mul]
    exact add_le_add hv (mul_le_mul_of_nonneg_left hu (zero_le_one.trans ht))
  filter_upwards [hh,hk] with x hx hy
  obtain ⟨Y,hn,he⟩ := hy
  dsimp only [Pi.add_apply]
  rw [show (A x).comp (R x) = (A x).comp (R x-Y) + (A x).comp Y by
    rw [ContinuousLinearMap.comp_sub,sub_add_cancel]]
  exact (capNorm_add_le _ _).trans (add_le_add
    ((capNorm_le_rank _).trans ((realRank_comp_le_right _ _).trans he))
    ((capNorm_comp_right _ _ ht hn).trans (mul_le_mul_of_nonneg_left hx (zero_le_one.trans ht))))

end HighDimensionalNeumannPolya
