module

public import HighDimensionalNeumannPolya.GridSymbolControl
public import HighDimensionalNeumannPolya.TraceCutoffRoot
public import HighDimensionalNeumannPolya.PhysicalCentralCutoff

/-! Physical weights on the extended frequency band. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}

def gridX (ε : ℝ≥0) (t : ℝ) (y : ι → Point d) := physicalXSymbol ε ((d:ℝ)/2) t ∘ y
def gridRoot (ε : ℝ≥0) (a t : ℝ) (y : ι → Point d) := FrozenTrial.cutoffRoot a ∘ gridX ε t y
def gridCenterWeight (y : ι → Point d) := physicalCentralCutoff ((d:ℝ)/2) ∘ y

namespace GridSymbolControl
variable (h : GridSymbolControl b y P S)
include h

theorem central : TraceSymbol d 20 S P (basisDiag b (gridCenterWeight y)) := by
  have hu : |(1:ℝ)| ≤ d := by rw [abs_one]; linarith only [h.two]
  have ha : |4/((d:ℝ)/2)| ≤ d := by
    have hd := h.large
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by linarith)]
    nlinarith
  have ht := (h.const hu).sub (h.norm_sq.step h.transition ha hu)
  rw [basisDiag_sub] at ht
  have he (i : ι) : 4/((d:ℝ)/2) * ‖y i‖^2 = 4*(‖y i‖^2 / ((d:ℝ)/2)) := by ring
  simpa only [gridCenterWeight,Function.comp_def,physicalCentralCutoff,
    FrozenTrial.centralCutoff,he] using! ht

theorem constant (he : (ε:ℝ) ≤ 1) (ht : |t| ≤ d) :
    TraceSymbol d 21 S P (gridConstant b y ε t) := by
  unfold gridConstant
  rw [← basisDiag_add]
  exact (h.const ht).add (h.regularization_bound he)

theorem linear (k : Fin d) : TraceSymbol d 8 S P (gridLinear b y k) :=
  (h.axis k).times_const (by simpa using h.two)

theorem shell (he : (ε:ℝ) ≤ 1) (ht : |t| ≤ d) :
    TraceSymbol d 23 S P (basisDiag b (gridX ε t y)) := by
  have hp : |(d:ℝ)/2| ≤ d := by rw [abs_of_nonneg (by positivity)]; linarith only [h.two]
  have hh := ((h.const hp).add (h.constant he ht)).sub h.norm_sq
  simpa only [gridConstant,basisDiag_add,basisDiag_sub,gridX,Function.comp_def,
    physicalXSymbol,add_assoc] using! hh

theorem root (he : (ε:ℝ) ≤ 1) (ht : |t| ≤ d) (ha : 0 < a) (ha' : a ≤ 1)
    (hD : 4/a ≤ d) :
    TraceSymbol d 89 S P (basisDiag b (gridRoot ε a t y)) :=
  (h.shell he ht).cutoffRoot h.transition ha ha' hD

end GridSymbolControl
end HighDimensionalNeumannPolya
