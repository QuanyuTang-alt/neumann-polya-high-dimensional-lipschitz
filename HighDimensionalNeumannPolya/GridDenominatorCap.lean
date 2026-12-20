module

public import HighDimensionalNeumannPolya.GridSymbolWeights

/-! Uniform powers for the denominator expansion including the central
penalty. All constants here have been absorbed into a lower dimension
threshold. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}

theorem TraceSymbol.cost {D : ℝ} {n : ℕ} {A : H →L[ℂ] H} (h : TraceSymbol D n S P A) :
    PowerCap D n S (gridComm P A) := by
  rw [gridComm,← neg_sub,traceNorm_neg (isTraceClass_of_finiteDimensional_domain _)]
  exact h.comm

namespace GridSymbolControl
variable (h : GridSymbolControl b y P S)
include h

theorem massD (he : (ε:ℝ) ≤ 1) (ht : |t| ≤ d) :
    PowerCap d 23 1 (gridMassD b y ε t) := by
  have h₁ := h.card.sum (f:=fun k => ‖gridLinear b y k‖) (fun k _ => (h.linear k).op) zero_le_one
  have h₂ := (PowerCap.unit h.two zero_le_one).mono
    (norm_nonneg (1 : H →L[ℂ] H)) ContinuousLinearMap.norm_id_le
  exact ((h.constant he ht).op.add h₁).add h₂

theorem costD (he : (ε:ℝ) ≤ 1) (ht : |t| ≤ d) :
    PowerCap d 23 S (gridCostD b y P ε t) := by
  have h₁ := h.card.sum (f:=fun k => gridComm P (gridLinear b y k))
    (fun k _ => (h.linear k).cost) h.nonneg
  have h₂ : PowerCap d 0 S (gridComm P 1) := by
    rw [gridComm,mul_one,one_mul,sub_self,traceNorm_zero]
    exact (PowerCap.unit h.two h.nonneg).mono le_rfl h.nonneg
  exact ((h.constant he ht).cost.add h₁).add h₂

theorem squareCost (he : (ε:ℝ) ≤ 1) (ht : |t| ≤ d) {l : ℝ} (hl : |l| ≤ d) :
    PowerCap d 49 S (gridSquareCost b y (gridCenterWeight y) P ε t l) := by
  have h₁ := (h.massD he ht).left (h.costD he ht)
  have h₂ := (h.central.times_const (a:=2) (by simpa using h.two)).cost
  exact (PowerCap.of_le h.two (abs_nonneg _) hl).left ((h₁.add h₁).add h₂)

end GridSymbolControl
end HighDimensionalNeumannPolya
