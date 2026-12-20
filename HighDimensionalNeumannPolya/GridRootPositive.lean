module

public import HighDimensionalNeumannPolya.GridTrialReference
public import HighDimensionalNeumannPolya.GramTrace
public import HighDimensionalNeumannPolya.FiniteNuclearTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Positivity of the sampled cutoff Gram matrix and its defect. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open scoped ComplexOrder
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem GridSource.p_complex_nonneg (C : GridSource d) (x : Point d) : 0 ≤ C.p x := by
  by_cases h : x ∈ (C.Ω : Set (Point d))
  · simp only [GridSource.p,spatialCutoffPositionSymbol,indicator_of_mem h]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩
  simp [GridSource.p,spatialCutoffPositionSymbol,h]

theorem GridBand.mat_nonneg (D : GridBand d ι H) (C : GridSource d) :
    0 ≤ D.mat C.p := by
  rw [GridBand.mat,gridPosition_integral _ _ _ _ C.int_p]
  apply integral_nonneg
  intro x
  rw [gridPlaneKernel,map_smul]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (C.p_complex_nonneg x))

theorem defect_positive {P : H →L[ℂ] H} (hp : 0 ≤ P) (hn : ‖P‖ ≤ 1) :
    0 ≤ P - P*P := by
  have hl := (CStarAlgebra.norm_le_one_iff_of_nonneg P hp).mp hn
  have h := Commute.mul_nonneg hp (sub_nonneg.mpr hl)
    ((Commute.one_right P).sub_right (Commute.refl P))
  rwa [mul_sub,mul_one] at h

theorem GridBand.loss_nonneg (D : GridBand d ι H) (C : GridSource d)
    (hn : ‖D.mat C.p‖ ≤ 1) (ε : ℝ≥0) (a t : ℝ) :
    0 ≤ D.rootLoss C ε a t :=
  (basisDiag_self _ _).conjugate_nonneg (defect_positive (D.mat_nonneg C) hn)

theorem traceNorm_positive_diagonal [FiniteDimensional ℂ H] (b : OrthonormalBasis ι ℂ H)
    {P : H →L[ℂ] H} (hp : 0 ≤ P) :
    traceNorm P = ∑ i, (gridEntry b P i i).re := by
  have ht := (positiveTrace_le_nuclearNorm P).trans_lt
    (isTraceClass_of_finiteDimensional_domain P).nuclearNorm_lt_top
  have h := nonnegative_operatorTrace_eq_positiveTrace hp ht
  change (nuclearNorm P).toReal = _
  rw [nonnegative_nuclearNorm_eq_positiveTrace hp ht,
    ← Complex.ofReal_re (positiveTrace P).toReal,← h,operatorTrace_eq_finite_diagonal b,Complex.re_sum]
  rfl

end HighDimensionalNeumannPolya
