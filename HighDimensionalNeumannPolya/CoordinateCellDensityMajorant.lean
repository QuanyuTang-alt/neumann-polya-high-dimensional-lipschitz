module

public import HighDimensionalNeumannPolya.SmoothCoordinateCellCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Actual density majorants on coordinate cubes. The original density is
retained and multiplied by the smooth cutoff. Leibniz bounds give
scale-dependent derivatives with constants chosen before the density.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem closedCoordinateCell_isClosed (center : EuclideanSpace ℝ ι) (h : ℝ) :
    IsClosed (closedCoordinateCell center h) := by
  unfold closedCoordinateCell
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_le ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const

def coordinateCellDensityMajorant (ρ : EuclideanSpace ℝ ι → ℝ)
    (center : EuclideanSpace ℝ ι) (h : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ρ x * scaledCoordinateCutoff ι center h x

theorem coordinateCellDensityMajorant_smooth
    {ρ : EuclideanSpace ℝ ι → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (center : EuclideanSpace ℝ ι) (h : ℝ) :
    ContDiff ℝ ∞ (coordinateCellDensityMajorant ρ center h) :=
  hρ.mul (scaledCoordinateCutoff_smooth ι center h)

theorem coordinateCellDensityMajorant_compact (ρ : EuclideanSpace ℝ ι → ℝ)
    (center : EuclideanSpace ℝ ι) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (coordinateCellDensityMajorant ρ center h) :=
  (scaledCoordinateCutoff_compact ι center hh).mul_left

theorem coordinateCellDensityMajorant_nonneg
    {ρ : EuclideanSpace ℝ ι → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (center x : EuclideanSpace ℝ ι) (h : ℝ) :
    0 ≤ coordinateCellDensityMajorant ρ center h x :=
  mul_nonneg (hρ x) (scaledCoordinateCutoff_nonneg ι center x h)

theorem coordinateCellDensityMajorant_le
    {ρ : EuclideanSpace ℝ ι → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (center x : EuclideanSpace ℝ ι) (h : ℝ) :
    coordinateCellDensityMajorant ρ center h x ≤ ρ x := by
  exact (mul_le_mul_of_nonneg_left (scaledCoordinateCutoff_le_one ι center x h)
    (hρ x)).trans_eq (mul_one _)

theorem coordinateCellDensityMajorant_eq_on_half_cell
    (ρ : EuclideanSpace ℝ ι → ℝ) (center x : EuclideanSpace ℝ ι)
    {h : ℝ} (hh : 0 < h) (hx : x ∈ closedCoordinateCell center (h / 2)) :
    coordinateCellDensityMajorant ρ center h x = ρ x := by
  rw [coordinateCellDensityMajorant, scaledCoordinateCutoff_one ι center x hh hx, mul_one]

theorem coordinateCellDensityMajorant_tsupport_subset
    (ρ : EuclideanSpace ℝ ι → ℝ) (center : EuclideanSpace ℝ ι)
    {h : ℝ} (hh : 0 < h) :
    tsupport (coordinateCellDensityMajorant ρ center h) ⊆ closedCoordinateCell center h := by
  apply closure_minimal _ (closedCoordinateCell_isClosed center h)
  intro x hx
  by_contra hn
  exact hx (by rw [coordinateCellDensityMajorant,
    scaledCoordinateCutoff_zero_off_cell ι center x hh hn, mul_zero])

theorem exists_coordinateCellDensityMajorant_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ρ →
      ∀ center : EuclideanSpace ℝ ι, ∀ h D : ℝ, 0 < h → 0 ≤ D →
        (∀ a ≤ n, ∀ x, ‖iteratedFDeriv ℝ a ρ x‖ ≤ D * h⁻¹ ^ a) →
        ∀ x, ‖iteratedFDeriv ℝ n (coordinateCellDensityMajorant ρ center h) x‖ ≤
          C * D * h⁻¹ ^ n := by
  classical
  let B : ℕ → ℝ := fun a => (exists_scaledCoordinateCutoff_derivative_bound ι a).choose
  have hB (a : ℕ) : 0 < B a ∧ ∀ center x : EuclideanSpace ℝ ι, ∀ h : ℝ, 0 < h →
      ‖iteratedFDeriv ℝ a (scaledCoordinateCutoff ι center h) x‖ ≤ B a * h⁻¹ ^ a :=
    (exists_scaledCoordinateCutoff_derivative_bound ι a).choose_spec
  let C := ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * B (n - a)
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Nat.cast_nonneg _) (hB _).1.le
  refine ⟨C + 1, by linarith, ?_⟩
  intro ρ hρ center h D hh hD hder x
  have hb := norm_iteratedFDeriv_mul_le hρ (scaledCoordinateCutoff_smooth ι center h) x
    (by simp : (n : WithTop ℕ∞) ≤ (∞ : ℕ∞ω))
  calc
    _ ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) *
        ‖iteratedFDeriv ℝ a ρ x‖ *
          ‖iteratedFDeriv ℝ (n - a) (scaledCoordinateCutoff ι center h) x‖ := hb
    _ ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) *
        (D * h⁻¹ ^ a) * (B (n - a) * h⁻¹ ^ (n - a)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hder a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) x)
          (Nat.cast_nonneg _))
        ((hB _).2 center x h hh) (norm_nonneg _)
        (by positivity)
    _ = C * D * h⁻¹ ^ n := by
      unfold C
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      have hsum : a + (n - a) = n :=
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      calc
        _ = ((n.choose a : ℝ) * B (n - a)) * D * (h⁻¹ ^ a * h⁻¹ ^ (n - a)) := by ring
        _ = _ := by rw [← pow_add, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hD)
        (pow_nonneg (inv_nonneg.mpr hh.le) n)

theorem integral_norm_iteratedFDeriv_cellMajorant_le
    (μ : Measure (EuclideanSpace ℝ ι)) (ρ : EuclideanSpace ℝ ι → ℝ)
    (center : EuclideanSpace ℝ ι) {h C : ℝ} (hh : 0 < h) (n : ℕ)
    (hfinite : μ (closedCoordinateCell center h) < (∞ : ℝ≥0∞))
    (hbound : ∀ x, ‖iteratedFDeriv ℝ n (coordinateCellDensityMajorant ρ center h) x‖ ≤ C) :
    (∫ x, ‖iteratedFDeriv ℝ n (coordinateCellDensityMajorant ρ center h) x‖ ∂μ) ≤
      μ.real (closedCoordinateCell center h) * C := by
  have hz (x : EuclideanSpace ℝ ι) (hx : x ∉ closedCoordinateCell center h) :
      iteratedFDeriv ℝ n (coordinateCellDensityMajorant ρ center h) x = 0 := by
    apply Function.notMem_support.mp
    intro hs
    exact hx (coordinateCellDensityMajorant_tsupport_subset ρ center hh
      (support_iteratedFDeriv_subset n hs))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedCoordinateCell center h)
    (fun x hx => by rw [hz x hx, norm_zero])]
  have hb := norm_setIntegral_le_of_norm_le_const
    (f := fun x => ‖iteratedFDeriv ℝ n (coordinateCellDensityMajorant ρ center h) x‖)
    hfinite (fun x _ => by simpa using hbound x)
  have hb' : |∫ x in closedCoordinateCell center h,
      ‖iteratedFDeriv ℝ n (coordinateCellDensityMajorant ρ center h) x‖ ∂μ| ≤
      C * μ.real (closedCoordinateCell center h) := by
    simpa only [Real.norm_eq_abs] using hb
  exact (le_abs_self _).trans
    (hb'.trans_eq (mul_comm _ _))

end HighDimensionalNeumannPolya
