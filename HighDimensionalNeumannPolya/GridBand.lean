module

public import HighDimensionalNeumannPolya.GridSandwich
public import HighDimensionalNeumannPolya.GridPlateauAxis

/-! A finite Fourier quadrature. The weights include the square roots
of cell volumes, and can include a momentum cutoff on the extended band. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

structure GridBand (d : ℕ) (ι H : Type) [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  b : OrthonormalBasis ι ℂ H
  ξ : ι → Point d
  w : ι → ℝ

namespace GridBand
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (D : GridBand d ι H) (f h : ι → ℝ) {a c : Point d → ℂ}

def y := physicalMomentum ∘ D.ξ
def mat (a : Point d → ℂ) := gridPosition D.b D.ξ D.w D.w a
def mass := gridMassNorm (f * D.w)
def piece (a : Point d → ℂ) := gridSandwich D.b f h (D.mat a)

omit [FiniteDimensional ℂ H] in
theorem piece_eq (a : Point d → ℂ) :
    D.piece f h a = gridPosition D.b D.ξ (f * D.w) (h * D.w) a := by
  rw [piece,mat,gridSandwich,gridPosition_left,gridPosition_right]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem mass_nonneg : 0 ≤ D.mass f := gridMassNorm_nonneg _

omit [FiniteDimensional ℂ H] in
theorem piece_trace (ha : Integrable a) :
    traceNorm (D.piece f h a) ≤ (∫ x, ‖a x‖) * D.mass f * D.mass h := by
  rw [piece_eq]
  exact gridPosition_trace _ _ _ _ ha

omit [FiniteDimensional ℂ H] in
theorem piece_sub (ha : Integrable a) (hc : Integrable c) :
    D.piece f h (a-c) = D.piece f h a - D.piece f h c := by
  rw [piece_eq,piece_eq,piece_eq,gridPosition_sub _ _ _ _ ha hc]

omit [FiniteDimensional ℂ H] in
theorem piece_error (ha : Integrable a) (hc : Integrable c) {s : ℝ}
    (hs : (∫ x, ‖a x - c x‖) ≤ s) :
    traceNorm (D.piece f h a - D.piece f h c) ≤ s * D.mass f * D.mass h := by
  rw [← piece_sub _ _ _ ha hc]
  exact (D.piece_trace f h (ha.sub hc)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (D.mass_nonneg f)) (D.mass_nonneg h))

variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞) {g : ℝ}

theorem piece_axis (hg : 0 < g) (j : Fin d) :
    traceNorm (gridBracket D.b (D.piece f h (plateauIndicator Ω (1/4))) (gridAxis D.y j)) ≤
      axisPrice Ω hf g j * D.mass f * D.mass h := by
  rw [piece_eq]
  exact gridPlateau_axis _ _ _ _ Ω hf hg j

theorem piece_factor (hg : 0 < g) (q : PrimaryRotationFactor d) :
    traceNorm (gridBracket D.b (D.piece f h (plateauIndicator Ω (1/4)))
      (primaryRotationFactorValue q ∘ D.y)) ≤
      rotationTraceConstant * (axisPrice Ω hf g q.1.1 * D.mass f * D.mass h) :=
  (gridBracket_factor_trace _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (D.piece_axis f h Ω hf hg _) rotationTraceConstant_nonneg)

end GridBand
end HighDimensionalNeumannPolya
