module

public import HighDimensionalNeumannPolya.PrimarySpace
public import HighDimensionalNeumannPolya.ConditionalRow
public import HighDimensionalNeumannPolya.PhysicalMatrixFamily
public import HighDimensionalNeumannPolya.OrdinaryAnalyticDenominator

/-! Finite momentum rows over the joint law. The fixed diagonal
offset allows the same definitions to handle the free operators. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : ℝ≥0} {t eig t₀ : ℝ}

structure PhysicalRow (d : ℕ) (ι H : Type) [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  b : OrthonormalBasis ι ℂ H
  y : ι → Point d
  m : ι → ℝ
  a : ι → ℝ
  W : H →L[ℂ] H
  self : IsSelfAdjoint W

def rowHeight (t₀ : ℝ) := min 1 (t₀/2)

theorem rowHeight_pos (ht : 0 < t₀) : 0 < rowHeight t₀ :=
  lt_min one_pos (half_pos ht)

theorem rowHeight_sq (ht : 0 < t₀) : rowHeight t₀ ^ 2 ≤ t₀ / 2 :=
  (pow_le_of_le_one (rowHeight_pos ht).le (min_le_left _ _) (by norm_num : (2:ℕ) ≠ 0)).trans
    (min_le_right _ _)

theorem primary_replace_box {p : PrimarySpace d} (hp : PrimaryBox ε p) (k : Fin d) {s : ℝ}
    (hs : s ∈ Icc (0 - primaryWidths d ε k) (0 + primaryWidths d ε k)) :
    ∀ i, |replaceCoordinate k p.2 s i| ≤ ε * decayWeight i.val := by
  intro i
  by_cases hi : i = k
  · subst i
    rw [replaceCoordinate_eq,abs_le]
    unfold primaryWidths baseWidth at hs
    constructor <;> linarith only [hs.1,hs.2]
  · rw [replaceCoordinate_ne hi]
    exact hp.2 i

theorem primary_replace_sign {p : PrimarySpace d} (hp : PrimaryBox ε p)
    (he : (ε:ℝ) ≤ 1/1000) (k : Fin d) {s σ : ℝ} (hσ : |σ| = 1)
    (hs : s ∈ Icc (0 - primaryWidths d ε k) (0 + primaryWidths d ε k))
    {y : Point d} (hy : 1/16 ≤ σ * y k) :
    1/32 ≤ σ * ⟪EuclideanSpace.basisFun (Fin d) ℝ k, y + replaceCoordinate k p.2 s⟫_ℝ := by
  have hh := (primary_replace_box hp k hs k).trans
    (mul_le_of_le_one_right ε.coe_nonneg (decayWeight_le_one _))
  rw [replaceCoordinate_eq] at hh
  have hl : |σ*s| ≤ 1/1000 := by rw [abs_mul,hσ,one_mul]; exact hh.trans he
  simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left, map_one,one_mul,
    PiLp.add_apply,replaceCoordinate_eq,mul_add]
  linarith only [hy,(abs_le.mp hl).1]

namespace PhysicalRow
variable (D : PhysicalRow d ι H)

def offset (eig l : ℝ) (i : ι) := eig * l * D.m i + D.a i

def matrix (ε : ℝ≥0) (t eig : ℝ) (p : PrimarySpace d) :=
  physicalMatrixFamily D.b ε t eig (D.offset eig p.1) D.y D.W p.2

theorem continuous_matrix (ε : ℝ≥0) (t eig : ℝ) : Continuous (D.matrix ε t eig) := by
  unfold matrix physicalMatrixFamily finiteBasisDiagonal physicalFrozenD offset
  fun_prop

theorem self_matrix (ε : ℝ≥0) (t eig : ℝ) (p : PrimarySpace d) :
    IsSelfAdjoint (D.matrix ε t eig p) :=
  physicalMatrixFamily_selfAdjoint _ _ _ _ _ _ D.self _

end PhysicalRow
end HighDimensionalNeumannPolya
