module

public import HighDimensionalNeumannPolya.GridSquareDenominator
public import HighDimensionalNeumannPolya.JointFreeDiagonal
public import HighDimensionalNeumannPolya.TwoReferences

/-! The two physical diagonal references on a single grid. The
penalty is a scalar parameter and may be frozen in the gap estimate. -/

@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open ComplexNeumann
open NeumannProduct (Point)

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : ℝ≥0} {t eig : ℝ}
  (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (m a : ι → ℝ)

def gridFree (ε : ℝ≥0) (t eig : ℝ) :=
  sideFree (basisDiag b a) (gridSquare b y m ε t eig)

def gridOffset (eig : ℝ) (j : Bool) (l : ℝ) : FreeDiagonal d ι H :=
  ⟨b,fun i => eig*l*m i - (if j then a i else 0),y⟩

omit [CompleteSpace H] in
theorem gridFree_diag (ε : ℝ≥0) (t eig : ℝ) (j : Bool) (p : PrimarySpace d) :
    gridFree b y m a ε t eig j p = (gridOffset b y m a eig j p.1).matrix ε t eig p.2 := by
  change _ = basisDiag b (fun i =>
    eig * physicalFrozenD ε t p.2 (y i)^2 + (eig*p.1*m i - (if j then a i else 0)))
  cases j <;> simp only [gridFree,sideFree,gridSquare,Bool.false_eq_true,↓reduceIte,
    basisDiag_sub,sub_zero,← add_sub_assoc]

omit [CompleteSpace H] in
theorem gridFree_measurable (ε : ℝ≥0) (t eig : ℝ) (j : Bool) :
    Measurable (gridFree b y m a ε t eig j) := by
  apply Continuous.measurable
  change Continuous (fun p => gridFree b y m a ε t eig j p)
  cases j <;> unfold gridFree sideFree gridSquare basisDiag finiteBasisDiagonal physicalFrozenD <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem gridFree_self (ε : ℝ≥0) (t eig : ℝ) (j : Bool) (p : PrimarySpace d) :
    IsSelfAdjoint (gridFree b y m a ε t eig j p) := by
  rw [gridFree_diag]
  exact FreeDiagonal.self_matrix _ _ _ _ _

theorem gridFree_unit (hd : 24 ≤ d) (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1)
    (ht : 0 < t) (hg : 1/2 ≤ eig) (j : Bool) :
    ∀ᵐ p ∂parametersLaw d ε, IsUnit (gridFree b y m a ε t eig j p) := by
  let := primaryLaw_probability d he
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  apply (Measure.ae_prod_iff_ae_ae ((gridFree_measurable b y m a ε t eig j)
    Units.isOpen.measurableSet)).mpr
  filter_upwards with l
  let D := gridOffset b y m a eig j l
  filter_upwards [D.regular he he' ht hg] with r hr
  rw [gridFree_diag]
  exact D.unit_matrix hr

def GridGap (k : Fin d) (g : ℝ) (Y : H →L[ℂ] H) : Prop :=
  ∀ i j, ⟪b i,Y (b j)⟫_ℂ ≠ 0 → g ≤ |(y i - y j) k|

end HighDimensionalNeumannPolya
