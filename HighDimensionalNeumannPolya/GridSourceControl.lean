module

public import HighDimensionalNeumannPolya.GridBandCosts
public import HighDimensionalNeumannPolya.GridSymbolWeights

/-! The elementary requirements on a quadrature for the trace bounds.
The total frequency mass is measured in units of the free ball mass. -/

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
variable {w : ℝ}

structure Coarse (D : GridBand d ι H) (C : GridSource d) (w : ℝ) : Prop where
  large : 100 ≤ (d:ℝ)
  transition : transitionFourierCost ≤ d
  rotation : rotationTraceConstant ≤ d
  source : sourceConstant C.L ≤ d
  nonneg : 0 ≤ w
  radius : ∀ i, ‖D.y i‖ ≤ d
  mass : gridMassNorm D.w ^ 2 ≤ d*w
  norm : ‖D.mat C.p‖ ≤ 1

namespace Coarse
variable (h₀ : D.Coarse C w)
include h₀

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem two : 2 ≤ (d:ℝ) := by linarith only [h₀.large]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem coord (j : Fin d) (i : ι) : |gridAxis D.y j i| ≤ d := by
  rw [gridAxis,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (D.y i) j).trans (h₀.radius i)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem price : PowerCap d 1 C.S C.price :=
  ⟨h₀.two,C.price_nonneg,by rw [pow_one]; exact mul_le_mul_of_nonneg_right h₀.source C.S_nonneg⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem massCap : PowerCap d 1 w (D.mass 1 * D.mass 1) := by
  refine ⟨h₀.two,mul_nonneg (D.mass_nonneg _) (D.mass_nonneg _),?_⟩
  simpa only [GridBand.mass,one_mul,← sq,pow_one] using h₀.mass

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem axisCap (j : Fin d) :
    PowerCap d 2 C.S (axisPrice C.Ω C.fin 1 j) := by
  refine ⟨h₀.two,C.axis_nonneg zero_lt_one j,(C.axis_le_axes zero_lt_one j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num; nlinarith only [h₀.large]) C.S_nonneg

omit h₀ [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem unitPair : D.Pair 1 1 1 (D.mass 1 * D.mass 1) :=
  ⟨fun _ => by simp,fun _ => by simp,le_rfl⟩

omit h₀ [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem piece_unit (D : GridBand d ι H) (a : Point d → ℂ) :
    D.piece 1 1 a = D.mat a := by
  change gridSandwich D.b (fun _ => 1) (fun _ => 1) _ = _
  simp [gridSandwich]

theorem symbols : GridSymbolControl D.b D.y (D.mat C.p) (C.S*w) := by
  refine ⟨h₀.large,mul_nonneg C.S_nonneg h₀.nonneg,h₀.transition,h₀.rotation,?_⟩
  intro j
  constructor
  · exact (PowerCap.of_le h₀.two (norm_nonneg _)
      (basisDiag_norm D.b (Nat.cast_nonneg d) (h₀.coord j))).raise (by decide)
  · have ha := (unitPair (D:=D)).axis C zero_lt_one j
    have he := (unitPair (D:=D)).position C
    rw [piece_unit] at ha
    rw [piece_unit,piece_unit] at he
    have ht := gridBracket_trace_smooth _ (Nat.cast_nonneg d) (h₀.coord j) ha he
    have hr := (PowerCap.of_le h₀.two (by norm_num) h₀.two).left
      (PowerCap.of_le h₀.two (Nat.cast_nonneg d) le_rfl)
    exact (((h₀.axisCap j).mul h₀.massCap).add
      (hr.left (h₀.price.mul h₀.massCap))).mono (traceNorm_nonneg _) ht |>.raise (by decide)

end Coarse
end GridBand
end HighDimensionalNeumannPolya
