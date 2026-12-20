module

public import HighDimensionalNeumannPolya.GridTrialReference
public import HighDimensionalNeumannPolya.GridTrialComparison
public import HighDimensionalNeumannPolya.GridDenominatorCap

/-! The physical grid at a trial time and a spectral threshold. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}

structure GridWindow (d : ℕ) (ε : ℝ≥0) (a q t l : ℝ) : Prop where
  positive : 0 < (ε:ℝ)
  small : (ε:ℝ) ≤ 1/1000
  root : 0 < a
  upper : a ≤ 1
  large : 4/a ≤ d
  bottom : 0 < q
  level : q ≤ t
  top : t ≤ d
  low : 1/2 ≤ l
  high : l ≤ 2

namespace GridBand
variable {D : GridBand d ι H} {C : GridSource d} {q l w : ℝ}

def primary (h : D.Coarse C w) (v : GridWindow d ε a q t l) : PrimaryGrid d ι H where
  b := D.b
  y := D.y
  m := gridCenterWeight D.y
  ε := ε
  t₀ := q
  t := t
  eig := l
  L := 2*d
  dimension := by exact_mod_cast (show 24 ≤ (d:ℝ) by linarith only [h.large])
  positive := v.positive
  small := v.small
  bottom := v.bottom
  level := v.level
  threshold := v.low
  radius := by linarith only [h.large]
  bounded i := by linarith only [h.radius i,h.large]
  penalty i := FrozenTrial.centralCutoff_nonneg _

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem primary_central (h : D.Coarse C w) (v : GridWindow d ε a q t l) :
    (primary h v).CentralPenalty := fun _ => rfl

omit [FiniteDimensional ℂ H] in
theorem primary_diagonal (h : D.Coarse C w) (v : GridWindow d ε a q t l) (i : SignedSlot d) :
    IsSelfAdjoint (gridDiagonalTrial D.b D.y (signedSteps d) (D.trial C ε a t) i) :=
  ((primary_central h v).admissible (D.trial_self C ε a t) i).self

end GridBand
end HighDimensionalNeumannPolya
