module

public import HighDimensionalNeumannPolya.GridFree
public import HighDimensionalNeumannPolya.RowReferences
public import HighDimensionalNeumannPolya.ActiveRowEstimates

/-! Realization of the two reference channels by the physical rows.
No sign assumption is needed on either free diagonal. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {P : Type} [MeasurableSpace P] {μ : Measure P} {d : ℕ}
  {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : P → H →L[ℂ] H} {u v : ℝ}

theorem WeakCompression.mono (h : WeakCompression μ A u) (hu : u ≤ v) :
    WeakCompression μ A v := by
  refine ⟨h.measurable,h.self,?_⟩
  intro K _ _ _ _ C a ha
  exact (h.budget K C a ha).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu ha.le) (sq_nonneg _))

variable [FiniteDimensional ℂ H] {ε : ℝ≥0} {t t₀ eig : ℝ}
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {m : ι → ℝ}
  {W U : H →L[ℂ] H} {q : RowDirection d}

def gridRow (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (m : ι → ℝ)
    (W : H →L[ℂ] H) (hw : IsSelfAdjoint W) : PhysicalRow d ι H :=
  ⟨b,y,m,fun _ => 0,W,hw⟩

omit [FiniteDimensional ℂ H] in
theorem gridRow_eq (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (m : ι → ℝ)
    (hw : IsSelfAdjoint W) (ε : ℝ≥0) (t eig : ℝ) :
    (gridRow b y m W hw).matrix ε t eig =
      fun p => gridSquare b y m ε t eig p - W := by
  funext p
  rw [PhysicalRow.matrix_eq]
  unfold PhysicalRow.entry PhysicalRow.offset gridRow gridSquare
  simp only [add_zero]

def gridReferenceCost (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (m a : ι → ℝ)
    (U W : H →L[ℂ] H) (ε : ℝ≥0) (t eig : ℝ) :=
  sideCost U W (basisDiag b a) (gridSquareCost b y m U ε t eig)

theorem gridRow_references (hd : 24 ≤ d) (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1/1000)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hg : 1/2 ≤ eig)
    (hu : ‖U‖ ≤ 1) (a : ι → ℝ) (hw : IsSelfAdjoint W)
    (hs : (gridRow b y m W hw).Supported q) (hv : PhysicalRow.weakCost q ε t₀ ≤ v) :
    RowReferences (parametersLaw d ε) (fun p => gridSquare b y m ε t eig p-W)
      (gridFree b y m a ε t eig) v (gridReferenceCost b y m a U W ε t eig) := by
  have h := hs.estimates he he' ht₀ ht hg
  rw [gridRow_eq] at h
  exact rowReferences_of_comm (parametersLaw_box d he) hu (h.2.mono hv) h.1
    (gridFree_self b y m a ε t eig)
    (gridFree_unit b y m a hd he (by linarith) (ht₀.trans_le ht) hg)
    (gridSquare_trace b y m U he' t eig)

end HighDimensionalNeumannPolya
