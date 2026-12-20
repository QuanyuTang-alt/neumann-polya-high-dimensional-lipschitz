module

public import HighDimensionalNeumannPolya.GridSourceControl

/-! Unweighted trace powers of the displacement and gradient errors. -/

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
namespace Coarse
variable {w : ℝ} (h₀ : D.Coarse C w)
include h₀

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem dimension : PowerCap d 1 1 d := PowerCap.of_le h₀.two (by positivity) le_rfl

omit [FiniteDimensional ℂ H] in
theorem scalar : TraceCap d 2 (C.S*w) (D.mat C.q) := by
  have hx := (unitPair (D:=D)).scalar C
  rw [piece_unit] at hx
  exact (h₀.price.mul h₀.massCap).mono (traceNorm_nonneg _) hx

omit [FiniteDimensional ℂ H] in
theorem vector (j : Fin d) : TraceCap d 3 (C.S*w) (D.mat (C.r j)) := by
  have h := (Finset.single_le_sum (fun i _ => traceNorm_nonneg (D.piece 1 1 (C.r i)))
    (Finset.mem_univ j)).trans ((unitPair (D:=D)).vector C)
  have hs := h₀.dimension.mono (Real.sqrt_nonneg _) ((Real.sqrt_le_left (Nat.cast_nonneg d)).mpr (le_self_pow₀ h₀.dimension.one_le (by decide)))
  rw [piece_unit] at h
  exact ((hs.left h₀.price).mul h₀.massCap).mono (traceNorm_nonneg _) h

theorem bracket {n : ℕ} {A : H →L[ℂ] H} (j : Fin d) (h : TraceCap d n (C.S*w) A) :
    TraceCap d (6+n+1) (C.S*w) (gridBracket D.b A (gridAxis D.y j)) := by
  have hk := (h₀.symbols.axis j).op
  exact ((h.left hk).sub (h.right hk)).raise (by omega)

theorem displacement :
    TraceCap d 14 (C.S*w) (gridDisplacement D.b D.y (D.mat C.p)) :=
  TraceCap.sum h₀.symbols.card (fun j _ =>
    h₀.bracket j (h₀.symbols.axis j).comm) h₀.symbols.nonneg

theorem gradient :
    TraceCap d 11 (C.S*w) (gridGradient D.b D.y (fun i => D.mat (C.r i))) :=
  TraceCap.sum h₀.symbols.card (fun j _ => h₀.bracket j (h₀.vector j)) h₀.symbols.nonneg

theorem remainder :
    TraceCap d 15 (C.S*w)
      (gridRemainder D.b D.y (D.mat C.p) (D.mat C.q) (fun i => D.mat (C.r i))) := by
  have hi : PowerCap d 0 1 ‖Complex.I‖ :=
    by rw [Complex.norm_I]; exact PowerCap.unit h₀.two zero_le_one
  have ht : PowerCap d 1 1 ‖(2:ℂ)‖ :=
    PowerCap.of_le h₀.two (norm_nonneg _) (by simpa using h₀.two)
  exact h₀.displacement.add (((h₀.gradient.smul hi).sub h₀.scalar).smul ht)

end Coarse
end GridBand
end HighDimensionalNeumannPolya
