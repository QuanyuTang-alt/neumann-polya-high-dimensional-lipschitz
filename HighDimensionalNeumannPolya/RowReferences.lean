module

public import HighDimensionalNeumannPolya.TwoReferences
public import HighDimensionalNeumannPolya.ChannelAverage

/-! Two diagonal references for one coupled row. All spaces can be
taken to be copies of the original finite momentum grid. -/

@[expose] public noncomputable section
open Set MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P H : Type} [MeasurableSpace P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {μ : Measure P} {U W M : H →L[ℂ] H} {D : P → H →L[ℂ] H}
  {u z : ℝ}

structure RowReferences (μ : Measure P) (A : P → H →L[ℂ] H)
    (R : Bool → P → H →L[ℂ] H) (u z : ℝ) : Prop where
  channels : ∃ (ι : Type) (_ : Fintype ι) (E : Bool → DiagonalChannel P H H (Copies ι H)),
    DiagonalChannel.Control μ A 1 E u 1 ∧ (∀ j, (E j).M = R j) ∧ (∀ j, (E j).F = 1) ∧
      (∀ j, ‖(E j).B‖ ≤ 2) ∧ (∀ j, hilbertSchmidtNorm (E j).X^2 ≤ z) ∧
      (∀ j, hilbertSchmidtNorm (E j).Y^2 ≤ z)

theorem rowReferences_of_trace {s : Set P} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hh : ‖U‖ ≤ 1) (ha : WeakCompression μ (fun x => D x - W) u)
    (hu : ∀ᵐ x ∂μ, IsUnit (D x - W))
    (hr : ∀ j x, IsSelfAdjoint (sideFree M D j x))
    (hv : ∀ j, ∀ᵐ x ∂μ, IsUnit (sideFree M D j x))
    (he : UniformTrace (Set.univ ×ˢ s) (sideError U W M D) z) :
    RowReferences μ (fun x => D x - W) (sideFree M D) u z := by
  obtain ⟨ι,hi,X,Y,V,hx,hy,hv',he'⟩ := he.factor
  let E (j : Bool) : DiagonalChannel P H H (Copies ι H) :=
    ⟨sideFree M D j,1,sideWeight U j,X,Y,fun x => V (j,x)⟩
  refine ⟨ι,hi,E,?_,fun _ => rfl,fun _ => rfl,sideWeight_bound U hh,fun _ => hx,fun _ => hy⟩
  refine ⟨ha,hu,?_,hr,hv,?_,?_⟩
  · have h (j : Bool) : (E j).B.comp (E j).F = sideWeight U j :=
      mul_one (sideWeight U j)
    simp only [h,sideWeight_sum]
  · intro j
    filter_upwards [hs] with x hx
    exact he' (j,x) ⟨trivial,hx⟩
  · intro j
    filter_upwards [hs] with x hx
    exact hv' (j,x) ⟨trivial,hx⟩

theorem rowReferences_of_comm {s : Set P} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hh : ‖U‖ ≤ 1) (ha : WeakCompression μ (fun x => D x - W) u)
    (hu : ∀ᵐ x ∂μ, IsUnit (D x - W))
    (hr : ∀ j x, IsSelfAdjoint (sideFree M D j x))
    (hv : ∀ j, ∀ᵐ x ∂μ, IsUnit (sideFree M D j x))
    (he : UniformTrace s (fun x => U * D x - D x * U) z) :
    RowReferences μ (fun x => D x - W) (sideFree M D) u (sideCost U W M z) :=
  rowReferences_of_trace hs hh ha hu hr hv (sideError_trace U W M D he)

end HighDimensionalNeumannPolya
