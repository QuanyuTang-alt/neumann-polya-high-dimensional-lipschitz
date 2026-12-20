module

public import HighDimensionalNeumannPolya.WeakCompression

/-! Expected rank bounds for operator-norm approximation. The envelope
is measurable. Neither the error nor the choice of low-rank approximant
has to be measurable. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type} [MeasurableSpace P] {μ : Measure P} {H K J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  {A B : P → H →L[ℂ] K} {T U a b : ℝ}

def AverageCut (μ : Measure P) (A : P → H →L[ℂ] K) (T a : ℝ) : Prop :=
  ∃ w : P → ℝ, Integrable w μ ∧ (∫ x, w x ∂μ) ≤ a ∧ ∀ᵐ x ∂μ, NormRankCut (A x) T (w x)

theorem AverageCut.bound (h : ∀ᵐ x ∂μ, ‖A x‖ ≤ T) : AverageCut μ A T 0 :=
  ⟨fun _ => 0,integrable_zero _ _ _,by simp,h.mono (fun _ hx => NormRankCut.exact _ hx)⟩

theorem AverageCut.mono (h : AverageCut μ A T a) (ht : T ≤ U) (ha : a ≤ b) :
    AverageCut μ A U b := by
  obtain ⟨w,hi,hu,hh⟩ := h
  exact ⟨w,hi,hu.trans ha,hh.mono (fun _ hx => hx.mono ht le_rfl)⟩

theorem AverageCut.congr (h : AverageCut μ A T a) (he : A =ᵐ[μ] B) :
    AverageCut μ B T a := by
  obtain ⟨w,hi,hu,hh⟩ := h
  refine ⟨w,hi,hu,?_⟩
  filter_upwards [hh,he] with x hx e
  rwa [← e]

theorem AverageCut.add [FiniteDimensional ℂ K] (h : AverageCut μ A T a)
    (k : AverageCut μ B U b) : AverageCut μ (fun x => A x + B x) (T+U) (a+b) := by
  obtain ⟨w,hi,hu,hh⟩ := h
  obtain ⟨z,hj,hv,hk⟩ := k
  refine ⟨_,hi.add hj,?_,?_⟩
  · rw [integral_add' hi hj]
    exact add_le_add hu hv
  · filter_upwards [hh,hk] with x hx hy
    exact hx.add hy

theorem AverageCut.comp [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
    {D : P → K →L[ℂ] J} (h : AverageCut μ D T a) (k : AverageCut μ A U b) :
    AverageCut μ (fun x => (D x).comp (A x)) (T*U) (a+b) := by
  obtain ⟨w,hi,hu,hh⟩ := h
  obtain ⟨z,hj,hv,hk⟩ := k
  refine ⟨_,hi.add hj,?_,?_⟩
  · rw [integral_add' hi hj]
    exact add_le_add hu hv
  · filter_upwards [hh,hk] with x hx hy
    exact hx.comp hy

theorem AverageCut.sum [FiniteDimensional ℂ K] {ι : Type} (s : Finset ι)
    (F : ι → P → H →L[ℂ] K) {t u : ι → ℝ} (h : ∀ i ∈ s, AverageCut μ (F i) (t i) (u i)) :
    AverageCut μ (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, t i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact AverageCut.bound (Eventually.of_forall fun _ => by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable [CompleteSpace H] [CompleteSpace K] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] [IsFiniteMeasure μ]
  {M : P → H →L[ℂ] H}

theorem WeakCompression.average_cut (h : WeakCompression μ M a) (C : K →L[ℂ] H)
    (ht : 0 < T) :
    AverageCut μ (fun x => compressedResolvent (M x) C) T (2*a*T⁻¹*hilbertSchmidtNorm C^2) := by
  obtain ⟨w,hi,hb,hh⟩ := h.cut C ht
  exact ⟨w,hi,hb,Eventually.of_forall hh⟩

theorem WeakCompression.average_block (h : WeakCompression μ M a) (C : K →L[ℂ] H)
    (R : J →L[ℂ] H) (ht : 0 < T) :
    AverageCut μ (fun x => inverseBlock (M x) C R) T
      (2*a*T⁻¹*(hilbertSchmidtNorm C^2 + hilbertSchmidtNorm R^2)) := by
  obtain ⟨w,hi,hb,hh⟩ := h.block_cut C R ht
  exact ⟨w,hi,hb,Eventually.of_forall hh⟩

end HighDimensionalNeumannPolya
