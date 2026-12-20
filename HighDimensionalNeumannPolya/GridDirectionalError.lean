module

public import HighDimensionalNeumannPolya.RadialFullSpectrum
public import HighDimensionalNeumannPolya.GridRotatedSpectra
public import HighDimensionalNeumannPolya.AxisDensityMoments

/-! Measurable directional and far-error budgets on the rotation group.
The additive slack at both orders permits a finite approximation for
each frame without choosing a measurable family of partitions. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)
variable {a : ℝ} {n : ℕ}

def line (a : ℝ) (i : Fin d) (U : OrthogonalFrame d) :=
  movingMoment C.mainSpectrum a 1 i U + (d:ℝ)⁻¹ * C.S

def far (a : ℝ) (n : ℕ) (U : OrthogonalFrame d) :=
  (∑ i, movingMoment C.fullSpectrum a n i U) + ((d:ℝ)^n)⁻¹ * C.S

theorem line_int (ha : 0 < a) (i : Fin d) : Integrable (C.line a i) (frameAverage d) :=
  (movingMoment_integrable ha 1 C.int_main i).add (integrable_const _)

theorem far_int (ha : 0 < a) (n : ℕ) : Integrable (C.far a n) (frameAverage d) :=
  (integrable_finsetSum _ fun i _ => movingMoment_integrable ha n C.int_full i).add
    (integrable_const _)

theorem line_gt (hd : 0 < d) (hs : 0 < C.S) (a : ℝ) (i : Fin d) (U : OrthogonalFrame d) :
    movingMoment C.mainSpectrum a 1 i U < C.line a i U :=
  lt_add_of_pos_right _ (by positivity)

theorem far_gt (hd : 0 < d) (hs : 0 < C.S) (a : ℝ) (n : ℕ) (i : Fin d)
    (U : OrthogonalFrame d) :
    movingMoment C.fullSpectrum a n i U < C.far a n U :=
  lt_of_le_of_lt (Finset.single_le_sum (fun j _ => movingMoment_nonneg C.full_nonneg a n j U)
    (Finset.mem_univ i)) (lt_add_of_pos_right _ (by positivity))

theorem line_nonneg (a : ℝ) (i : Fin d) (U : OrthogonalFrame d) : 0 ≤ C.line a i U :=
  add_nonneg (movingMoment_nonneg C.main_nonneg _ _ _ _) (mul_nonneg (by positivity) C.S_nonneg)

theorem far_nonneg (a : ℝ) (n : ℕ) (U : OrthogonalFrame d) : 0 ≤ C.far a n U :=
  add_nonneg (Finset.sum_nonneg fun _ _ => movingMoment_nonneg C.full_nonneg _ _ _ _)
    (mul_nonneg (by positivity) C.S_nonneg)

theorem axis_le_line (ha : 0 < a) (ha' : a ≤ 1/2) (i : Fin d) (U : OrthogonalFrame d) :
    axisEnergy (C.rotate U).Ω (C.rotate U).fin i ≤ C.line a i U := by
  rw [axisEnergy_eq]
  refine (axisMass_le_moving (C.rotate U).int_χ C.int_main ha ha' 1 i U ?_).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) C.S_nonneg))
  intro v
  have he : (C.rotate U).χ = C.χ ∘ (frameIsometry U).symm :=
    funext (positionIndicator_orthogonalDomain _ _)
  rw [he,Real.fourier_comp_linearIsometry,(frameIsometry U).symm_apply_apply]
  exact C.χ_le_main v

theorem p_lt_line (hd : 0 < d) (hs : 0 < C.S) (ha : 0 < a) (i : Fin d)
    (U : OrthogonalFrame d) :
    axisMass a 1 i (C.rotate U).p < C.line a i U :=
  (axisMass_le_moving (C.rotate U).int_p C.int_main ha le_rfl 1 i U
    (C.rotate_p_fourier U)).trans_lt (C.line_gt hd hs _ _ _)

theorem all_lt_far (hd : 0 < d) (hs : 0 < C.S) (ha : 0 < a) (n : ℕ) (i : Fin d)
    (U : OrthogonalFrame d) :
    axisMass a n i (C.rotate U).p < C.far a n U ∧
    axisMass a n i (C.rotate U).q < C.far a n U ∧
    ∀ j, axisMass a n i ((C.rotate U).r j) < C.far a n U := by
  have h := C.far_gt hd hs a n i U
  exact ⟨(axisMass_le_moving (C.rotate U).int_p C.int_full ha le_rfl n i U
    (fun v => (C.rotate_p_fourier U v).trans (C.main_le_full v))).trans_lt h,
    (axisMass_le_moving (C.rotate U).int_q C.int_full ha le_rfl n i U
      (C.rotate_q_fourier U)).trans_lt h,
    fun j => (axisMass_le_moving ((C.rotate U).int_r j) C.int_full ha le_rfl n i U
      (C.rotate_r_full U j)).trans_lt h⟩

end GridSource
end HighDimensionalNeumannPolya
