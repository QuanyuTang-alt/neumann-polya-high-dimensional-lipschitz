module

public import HighDimensionalNeumannPolya.GridCoupledRows

/-! The geometric and spectral data of a common momentum grid for
the original row, the auxiliary inputs and the angular outputs. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

structure PrimaryGrid (d : ℕ) (ι H : Type) [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  b : OrthonormalBasis ι ℂ H
  y : ι → Point d
  m : ι → ℝ
  ε : ℝ≥0
  t₀ : ℝ
  t : ℝ
  eig : ℝ
  L : ℝ
  dimension : 24 ≤ d
  positive : 0 < (ε:ℝ)
  small : (ε:ℝ) ≤ 1/1000
  bottom : 0 < t₀
  level : t₀ ≤ t
  threshold : 1/2 ≤ eig
  radius : 4 ≤ L
  bounded : ∀ i, ‖y i‖ + 8 ≤ L
  penalty : ∀ i, 0 ≤ m i

namespace PrimaryGrid
variable {d : ℕ} {ι ρ H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] (G : PrimaryGrid d ι H)

def law := parametersLaw d G.ε
instance : IsProbabilityMeasure G.law := parametersLaw_probability d G.positive

def free (p : PrimarySpace d) := gridSquare G.b G.y G.m G.ε G.t G.eig p
def op (W : H →L[ℂ] H) (p : PrimarySpace d) := G.free p - W
def row (W : ρ → H →L[ℂ] H) (i : ρ) (p : PrimarySpace d) := G.op (W i) p
def cost (q : RowDirection d) := PhysicalRow.weakCost q G.ε G.t₀
def countCost (q : RowDirection d) := rowCountConstant * RowDirection.cost q G.ε G.t₀

def active (q : RowDirection d) (i : ι) := RowDirection.active q (G.y i) (G.m i)

structure Admissible (q : RowDirection d) (W : H →L[ℂ] H) : Prop where
  self : IsSelfAdjoint W
  support : ∀ i, ¬ G.active q i → W (G.b i) = 0

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem measurable_op (W : H →L[ℂ] H) : Measurable (G.op W) := by
  apply Continuous.measurable
  unfold op free gridSquare basisDiag finiteBasisDiagonal physicalFrozenD
  fun_prop

omit [FiniteDimensional ℂ H] in
theorem self_op {W : H →L[ℂ] H} (hw : IsSelfAdjoint W) (p : PrimarySpace d) :
    IsSelfAdjoint (G.op W p) := (basisDiag_self G.b _).sub hw

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem countCost_nonneg (q : RowDirection d) : 0 ≤ G.countCost q :=
  mul_nonneg rowCountConstant_pos.le (RowDirection.cost_nonneg _ _ G.bottom)

variable {G} {W Y U : H →L[ℂ] H} {q : RowDirection d} {u : ℝ}

omit [FiniteDimensional ℂ H] in
theorem Admissible.supported (h : G.Admissible q W) :
    (gridRow G.b G.y G.m W h.self).Supported q :=
  ⟨G.penalty,fun i hi => ⟨h.support i hi,rfl⟩⟩

theorem Admissible.count (h : G.Admissible q W) (hy : IsSelfAdjoint Y)
    (hz : ∀ i, ¬ G.active q i → Y (G.b i) = 0) (j k : Bool) :
    (∫ p, |(finiteMatrixNegativeCountWithInclusion j (G.op W p - Y) : ℝ) -
      finiteMatrixNegativeCountWithInclusion k (G.op W p)| ∂G.law) ≤
        G.countCost q * traceNorm Y := by
  have hh := h.supported.count G.positive G.small G.bottom G.level G.threshold hy hz j k
  rw [gridRow_eq] at hh
  exact hh

def refCost (G : PrimaryGrid d ι H) (U W : H →L[ℂ] H) (a : ι → ℝ) :=
  gridReferenceCost G.b G.y G.m a U W G.ε G.t G.eig

theorem Admissible.references (h : G.Admissible q W) (hu : ‖U‖ ≤ 1)
    (a : ι → ℝ) (hv : G.cost q ≤ u) :
    RowReferences G.law (G.op W) (gridFree G.b G.y G.m a G.ε G.t G.eig) u
      (G.refCost U W a) :=
  gridRow_references G.dimension G.positive G.small G.bottom G.level G.threshold hu a
    h.self h.supported hv

end PrimaryGrid
end HighDimensionalNeumannPolya
