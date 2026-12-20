module

public import HighDimensionalNeumannPolya.GridRemainderCap
public import HighDimensionalNeumannPolya.TrialRootReference

/-! The sampled numerator against the actual free radial symbol. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
namespace GridBand
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {D : GridBand d ι H} {C : GridSource d} {f h : ι → ℝ} {g R M N m : ℝ}
variable {w a t : ℝ} {ε : ℝ≥0}

def trial (D : GridBand d ι H) (C : GridSource d) (ε : ℝ≥0) (a t : ℝ) :=
  let u := gridRoot ε a t D.y
  D.num C u (gridX ε t D.y * u) (u*u)

def freeWeight (ε : ℝ≥0) (a t : ℝ) (y : ι → Point d) :=
  let u := gridRoot ε a t y
  let x := gridX ε t y
  fun i => x i * (u i*u i) + (u i*u i) * x i - (u i*u i)*(u i*u i)

def rootLoss (D : GridBand d ι H) (C : GridSource d) (ε : ℝ≥0) (a t : ℝ) :=
  let U := basisDiag D.b (gridRoot ε a t D.y)
  let P := D.mat C.p
  U*(P-P*P)*U

omit [FiniteDimensional ℂ H] in
theorem trial_self (D : GridBand d ι H) (C : GridSource d) (ε : ℝ≥0) (a t : ℝ) :
    IsSelfAdjoint (D.trial C ε a t) := D.num_self C _ _ _

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem trial_eq (D : GridBand d ι H) (C : GridSource d) (ε : ℝ≥0) (a t : ℝ) :
    let U := basisDiag D.b (gridRoot ε a t D.y)
    D.trial C ε a t = trialMain (D.mat C.p) U (basisDiag D.b (gridX ε t D.y)) +
      gridSandwich D.b (gridRoot ε a t D.y) (gridRoot ε a t D.y)
        (gridRemainder D.b D.y (D.mat C.p) (D.mat C.q) (fun i => D.mat (C.r i))) := by
  simp only [trial,num,gridNumerator,threeWeightNumerator,trialMain,Pi.mul_def,
    ← basisDiag_mul,mul_assoc]
  rw [basisDiag_comm D.b (gridRoot ε a t D.y) (gridX ε t D.y)]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem freeWeight_eq (D : GridBand d ι H) (ε : ℝ≥0) (a t : ℝ) :
    basisDiag D.b (freeWeight ε a t D.y) =
    trialSymbol (basisDiag D.b (gridRoot ε a t D.y)) (basisDiag D.b (gridX ε t D.y)) := by
  simp only [trialSymbol,basisDiag_mul,basisDiag_add,basisDiag_sub,freeWeight]

theorem Coarse.trial_reference (h : D.Coarse C w)
    (he : (ε:ℝ) ≤ 1) (ht : |t| ≤ d) (ha : 0 < a) (ha' : a ≤ 1) (hd : 4/a ≤ d)
    (hu : TraceCap d 200 (C.S*w) (D.rootLoss C ε a t)) :
    TrialReference d 401 (C.S*w) (D.mat C.p) (D.trial C ε a t)
      (basisDiag D.b (freeWeight ε a t D.y)) ∧
    PowerCap d 401 1 ‖basisDiag D.b (freeWeight ε a t D.y)‖ := by
  have hx := h.symbols.shell he ht
  have hk := h.symbols.root he ht ha ha' hd
  rw [D.trial_eq,D.freeWeight_eq]
  have hh := trialMain_reference hk hx (by rw [basisDiag_mul D.b (gridRoot _ _ _ _),
    basisDiag_comm]) (basisDiag_self _ _) (D.self_mat C.int_p C.p_real) h.norm hu
  exact ⟨hh.perturb ((h.remainder.left hk.op).right hk.op),
    (trialSymbol_bound hk.op hx.op).raise (by decide)⟩

end GridBand
end HighDimensionalNeumannPolya
