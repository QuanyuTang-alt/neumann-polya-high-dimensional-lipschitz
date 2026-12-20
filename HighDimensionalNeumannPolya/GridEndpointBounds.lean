module

public import HighDimensionalNeumannPolya.GridSourceBounds
public import HighDimensionalNeumannPolya.GridSandwichTails
public import HighDimensionalNeumannPolya.GridBandSelf
public import HighDimensionalNeumannPolya.GridNumeratorSplit

/-! Common bounds for a pair of endpoints of the sampled numerator. -/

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

structure Pair (D : GridBand d ι H) (f h : ι → ℝ) (R M : ℝ) : Prop where
  left : ∀ i, |f i| ≤ R
  right : ∀ i, |h i| ≤ R
  mass : D.mass f * D.mass h ≤ M

def num (D : GridBand d ι H) (C : GridSource d) (u v z : ι → ℝ) :=
  gridNumerator D.b D.y u v z (D.mat C.p) (D.mat C.q) (fun i => D.mat (C.r i))

omit [FiniteDimensional ℂ H] in
theorem num_self (D : GridBand d ι H) (C : GridSource d) (u v z : ι → ℝ) :
    IsSelfAdjoint (D.num C u v z) :=
  gridNumerator_self _ _ _ _ _ _ _ _ (D.self_mat C.int_p C.p_real)
    (D.self_mat C.int_q C.q_real) (fun i => D.self_mat (C.int_r i) (C.r_real i))

namespace Pair
variable (hp : D.Pair f h R M)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem nonneg (hp : D.Pair f h R M) : 0 ≤ M :=
  (mul_nonneg (D.mass_nonneg f) (D.mass_nonneg h)).trans hp.mass

include hp
omit [FiniteDimensional ℂ H] in
theorem position (C : GridSource d) :
    traceNorm (D.piece f h C.p - D.piece f h C.plateau) ≤ C.price * M :=
  (D.piece_error f h C.int_p C.int_plateau C.plateau_le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp.mass C.price_nonneg)

omit [FiniteDimensional ℂ H] in
theorem scalar (C : GridSource d) :
    traceNorm (D.piece f h C.q) ≤ C.price * M := by
  refine (D.piece_trace f h C.int_q).trans ?_
  rw [mul_assoc]
  exact mul_le_mul C.q_le hp.mass (mul_nonneg (D.mass_nonneg _) (D.mass_nonneg _)) C.price_nonneg

omit [FiniteDimensional ℂ H] in
theorem vector (C : GridSource d) :
    ∑ i, traceNorm (D.piece f h (C.r i)) ≤ Real.sqrt d * C.price * M := by
  refine (Finset.sum_le_sum (fun i _ => D.piece_trace f h (C.int_r i))).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,mul_assoc]
  exact mul_le_mul C.r_le hp.mass (mul_nonneg (D.mass_nonneg _) (D.mass_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) C.price_nonneg)

theorem axis (C : GridSource d) (hg : 0 < g) (j : Fin d) :
    traceNorm (gridBracket D.b (D.piece f h C.plateau) (gridAxis D.y j)) ≤
      axisPrice C.Ω C.fin g j * M := by
  refine (D.piece_axis f h C.Ω C.fin hg j).trans ?_
  rw [mul_assoc]
  have := surfaceVolume_nonneg C.Ω C.fin
  have := axisEnergy_nonneg C.Ω C.fin j
  exact mul_le_mul_of_nonneg_left hp.mass (by unfold axisPrice; positivity)

theorem piece_far {a : Point d → ℂ} (hr : 0 ≤ R) (hb : GridFarBound D.b D.y g (D.mat a) m) :
    GridFarBound D.b D.y g (D.piece f h a) (R*(R*m)) :=
  hb.sandwich hr hp.left hp.right

end Pair
end GridBand
end HighDimensionalNeumannPolya
