module

public import HighDimensionalNeumannPolya.GridRectangleEntries
public import HighDimensionalNeumannPolya.GridRectangleIntegral
public import HighDimensionalNeumannPolya.CapNormEstimates

/-! Exact finite reconstruction at a parameter where every nonzero
entry has a unique stopping triple. This avoids any simultaneous
measurable selection of the finite sets of triples. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace HighDimensionalNeumannPolya

variable {ι κ : Type*} {Y : ι → NoiseSpace} {Z : κ → NoiseSpace}
    {S : Finset ι} {T : Finset κ}

theorem finite_grid_expansion {A : Type*} [AddCommMonoid A] (f : ι → κ → A)
    (x : NoiseSpace)
    (h : ∀ i j, f i j ≠ 0 → ∃! e : GridLevel,
      GridSelection gridStep e.1 e.2.1 e.2.2 (Y i) (Z j) x) :
    ∃ u : Finset GridLevel,
      (∑ i ∈ S, ∑ j ∈ T, f i j) = ∑ e ∈ u,
        e.rectangleSum (gridOwner e.level x) Y Z S T
          (fun s t => ∑ i ∈ s, ∑ j ∈ t, f i j) := by
  let p (i : ι) (j : κ) (e : GridLevel) :=
    GridSelection gridStep e.1 e.2.1 e.2.2 (Y i) (Z j) x
  let select : ι × κ → GridLevel := fun t =>
    if h' : f t.1 t.2 ≠ 0 then (h _ _ h').exists.choose else (0,0,0)
  let u := (S ×ˢ T).image select
  refine ⟨u, ?_⟩
  simp only [GridLevel.rectangleSum_content, GridLevel.picks_actual]
  rw [Finset.sum_comm (s := u)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm (s := u)]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h' : f i j = 0
  · simp [h']
  have hp : p i j (select (i,j)) := by
    simp only [select, dite_eq_left h']
    exact (h i j h').exists.choose_spec
  have hu : select (i,j) ∈ u :=
    Finset.mem_image_of_mem select (Finset.mem_product.mpr ⟨hi,hj⟩)
  rw [Finset.sum_eq_single_of_mem _ hu, ite_eq_left hp]
  intro e _ he
  exact ite_eq_right (fun hh => he ((h i j h').unique hh hp))

variable {J K : Type*}
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ J] [FiniteDimensional ℂ K]

omit [CompleteSpace J] in
theorem GridLevel.cap_rectangleSum (e : GridLevel) (a : NoiseIndex)
    (F : Finset ι → Finset κ → J →L[ℂ] K) :
    capNorm (e.rectangleSum a Y Z S T F) ≤
      e.rectangleSum a Y Z S T (fun s t => capNorm (F s t)) := by
  unfold rectangleSum
  apply (capNorm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => (capNorm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : e.picks a i j <;> simp [he]

end HighDimensionalNeumannPolya
