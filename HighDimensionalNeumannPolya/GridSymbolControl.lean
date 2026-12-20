module

public import HighDimensionalNeumannPolya.TraceRoot
public import HighDimensionalNeumannPolya.GridPlateauAxis

/-! Polynomial commutator bounds for the physical coordinates, the
radial weight, and the anisotropic regularization. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {P : H →L[ℂ] H}
  {S t a : ℝ} {ε : ℝ≥0}

structure GridSymbolControl (b : OrthonormalBasis ι ℂ H) (y : ι → Point d)
    (P : H →L[ℂ] H) (S : ℝ) : Prop where
  large : 100 ≤ (d:ℝ)
  nonneg : 0 ≤ S
  transition : transitionFourierCost ≤ d
  rotation : rotationTraceConstant ≤ d
  axis : ∀ j, TraceSymbol d 6 S P (basisDiag b (gridAxis y j))

namespace GridSymbolControl
variable (h : GridSymbolControl b y P S)
include h

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem two : 2 ≤ (d:ℝ) := by linarith only [h.large]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem card : PowerCap d 1 1 (Finset.univ : Finset (Fin d)).card := by
  rw [Finset.card_univ,Fintype.card_fin]
  exact PowerCap.of_le h.two (by positivity) le_rfl

omit [FiniteDimensional ℂ H] in
theorem const {u : ℝ} (hu : |u| ≤ d) :
    TraceSymbol d 1 S P (basisDiag b (fun _ => u)) :=
  TraceSymbol.const b h.nonneg (PowerCap.of_le h.two (abs_nonneg _) hu)

theorem norm_sq : TraceSymbol d 14 S P (basisDiag b (fun i => ‖y i‖^2)) := by
  have hh := TraceSymbol.sum h.card h.nonneg (fun k _ => (h.axis k).times (h.axis k))
  simpa only [basisDiag_sum,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,gridAxis,
    ← sq] using hh

theorem regularization_term (k : Fin d) :
    TraceSymbol d 17 S P (basisDiag b
      (fun i => decayWeight k.val * Real.sqrt (1 + (y i k)^2))) := by
  have hu : |(1:ℝ)| ≤ d := by rw [abs_one]; linarith only [h.two]
  have hk : TraceSymbol d 14 S P (basisDiag b (fun i => 1+(y i k)^2)) := by
    simpa only [basisDiag_add,gridAxis,← sq] using!
      (h.const hu).add ((h.axis k).times (h.axis k))
  have hw : |decayWeight k.val| ≤ d := by
    rw [abs_of_pos (decayWeight_pos _),decayWeight,div_le_iff₀ (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [h.two])
      (one_le_pow₀ (by simp))
  exact (hk.sqrt zero_lt_one (by simpa only [Real.sqrt_one,inv_one,abs_one] using hu)
    (fun i => le_add_of_nonneg_right (sq_nonneg _))).times_const hw

theorem regularization_bound (he : (ε:ℝ) ≤ 1) :
    TraceSymbol d 20 S P (basisDiag b (fun i => physicalRegularization ε (y i))) := by
  have hh := TraceSymbol.sum h.card h.nonneg (fun k _ => h.regularization_term k)
  rw [basisDiag_sum] at hh
  have he' : |20*(ε:ℝ)| ≤ d := by rw [abs_of_nonneg (by positivity)]; linarith only [he,h.large]
  simpa only [physicalRegularization,regularization,physicalMomentum_momentumToFrequency]
    using hh.times_const he'

end GridSymbolControl
end HighDimensionalNeumannPolya
