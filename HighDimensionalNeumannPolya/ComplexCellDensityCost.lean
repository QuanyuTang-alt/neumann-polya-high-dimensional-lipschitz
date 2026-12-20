module

public import HighDimensionalNeumannPolya.CoordinateCellDensityMajorant
public import HighDimensionalNeumannPolya.ScaledDirectionalDensityCostBound
public import Mathlib.Analysis.Complex.Basic

/-!
The real coordinate-cell density majorant as an actual complex-valued
density. The inclusion of the real numbers is an isometry, so the real
Fréchet bounds control the directional L1 norms in the spectral averaging
interfaces, with the measure of the full cell retained.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

def complexCoordinateCellDensityMajorant (ρ : EuclideanSpace ℝ ι → ℝ)
    (center : EuclideanSpace ℝ ι) (h : ℝ) (x : EuclideanSpace ℝ ι) : ℂ :=
  (coordinateCellDensityMajorant ρ center h x : ℂ)

theorem complexCoordinateCellDensityMajorant_smooth
    {ρ : EuclideanSpace ℝ ι → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (center : EuclideanSpace ℝ ι) (h : ℝ) :
    ContDiff ℝ ∞ (complexCoordinateCellDensityMajorant ρ center h) :=
  Complex.ofRealCLM.contDiff.comp (coordinateCellDensityMajorant_smooth hρ center h)

theorem complexCoordinateCellDensityMajorant_compact
    (ρ : EuclideanSpace ℝ ι → ℝ) (center : EuclideanSpace ℝ ι)
    {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (complexCoordinateCellDensityMajorant ρ center h) :=
  (coordinateCellDensityMajorant_compact ρ center hh).comp_left (by simp)

theorem norm_iteratedFDeriv_complexCellMajorant
    {ρ : EuclideanSpace ℝ ι → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (center x : EuclideanSpace ℝ ι) (h : ℝ) (a : ℕ) :
    ‖iteratedFDeriv ℝ a (complexCoordinateCellDensityMajorant ρ center h) x‖ =
      ‖iteratedFDeriv ℝ a (coordinateCellDensityMajorant ρ center h) x‖ :=
  Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (coordinateCellDensityMajorant_smooth hρ center h).contDiffAt (by simp)

theorem norm_directionalDensityDerivative_le_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) {v : E} (hv : ‖v‖ ≤ 1) (a : ℕ) (x : E) :
    ‖directionalDensityDerivative f v a x‖ ≤ ‖iteratedFDeriv ℝ a f x‖ := by
  unfold directionalDensityDerivative
  have hb := (iteratedFDeriv ℝ a f x).le_opNorm (fun _ => v)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  simpa only [mul_one] using
    hb.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv)
      (norm_nonneg (iteratedFDeriv ℝ a f x)))

theorem parameterDirectionalDensityDerivativeL1_complexCellMajorant_le
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasureOnCompacts μ]
    {ρ : EuclideanSpace ℝ ι → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (center : EuclideanSpace ℝ ι) {h C : ℝ} (hh : 0 < h) (a : ℕ)
    {v : EuclideanSpace ℝ ι} (hv : ‖v‖ ≤ 1)
    (hfinite : μ (closedCoordinateCell center h) < (∞ : ℝ≥0∞))
    (hbound : ∀ x, ‖iteratedFDeriv ℝ a (coordinateCellDensityMajorant ρ center h) x‖ ≤ C) :
    parameterDirectionalDensityDerivativeL1 μ
      (complexCoordinateCellDensityMajorant ρ center h) v a ≤
        μ.real (closedCoordinateCell center h) * C := by
  have hf := complexCoordinateCellDensityMajorant_smooth hρ center h
  have hc := complexCoordinateCellDensityMajorant_compact ρ center hh
  have hd := (integrable_directionalDensityDerivative (μ := μ) hf hc v a).norm
  have hri := ((coordinateCellDensityMajorant_smooth hρ center h).continuous_iteratedFDeriv
    (by simp : (a : WithTop ℕ∞) ≤ (∞ : ℕ∞ω))).integrable_of_hasCompactSupport (μ := μ)
      ((coordinateCellDensityMajorant_compact ρ center hh).iteratedFDeriv a)
  unfold parameterDirectionalDensityDerivativeL1
  apply (integral_mono hd hri.norm (fun x => ?_)).trans
    (integral_norm_iteratedFDeriv_cellMajorant_le μ ρ center hh a hfinite hbound)
  exact (norm_directionalDensityDerivative_le_iteratedFDeriv _ hv a x).trans_eq
    (norm_iteratedFDeriv_complexCellMajorant hρ center x h a)

theorem exists_complexCellMajorant_directionalL1_bound (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasureOnCompacts μ],
        ∀ ρ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ρ →
          ∀ center : EuclideanSpace ℝ ι, ∀ h D : ℝ, 0 < h → 0 ≤ D →
            μ (closedCoordinateCell center h) < (∞ : ℝ≥0∞) →
            (∀ j ≤ a, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ D * h⁻¹ ^ j) →
            ∀ v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 →
              parameterDirectionalDensityDerivativeL1 μ
                (complexCoordinateCellDensityMajorant ρ center h) v a ≤
                  C * D * μ.real (closedCoordinateCell center h) * h⁻¹ ^ a := by
  obtain ⟨C, hC, hb⟩ := exists_coordinateCellDensityMajorant_derivative_bound (ι := ι) a
  refine ⟨C, hC, ?_⟩
  intro μ _ ρ hρ center h D hh hD hfinite hder v hv
  exact (parameterDirectionalDensityDerivativeL1_complexCellMajorant_le
    μ hρ center hh a hv hfinite (hb ρ hρ center h D hh hD hder)).trans_eq (by ring)

theorem exists_complexCellMajorant_inverse_scale_cost_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasureOnCompacts μ],
        ∀ ρ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ρ →
          ∀ center v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 →
            ∀ h D b c κ : ℝ, 0 < h → 0 ≤ D → 0 < b → b ≤ 1 → 0 < c →
              c * h ≤ κ → μ (closedCoordinateCell center h) < (∞ : ℝ≥0∞) →
              (∀ j < 4, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ D * h⁻¹ ^ j) →
              ∀ q : ℕ, parameterDirectionalDensityCost μ
                (complexCoordinateCellDensityMajorant ρ center h) v κ (b * h) q ≤
                  C * D * μ.real (closedCoordinateCell center h) *
                    (c * b)⁻¹ ^ q * h⁻¹ ^ (2 * q) := by
  classical
  let A : ℕ → ℝ := fun a => (exists_complexCellMajorant_directionalL1_bound (ι := ι) a).choose
  have hA (a : ℕ) := (exists_complexCellMajorant_directionalL1_bound (ι := ι) a).choose_spec
  let C := ∑ a ∈ Finset.range 4, A a
  have hApos (a : ℕ) : 0 < A a := (hA a).1
  have hC : 0 < C := by
    exact Finset.sum_pos (fun a _ => hApos a) (by simp)
  refine ⟨4 * C, by positivity, ?_⟩
  intro μ _ ρ hρ center v hv h D b c κ hh hD hb hb1 hc hκ hfinite hder q
  have hder' (a : ℕ) (ha : a < 4) :
      parameterDirectionalDensityDerivativeL1 μ
        (complexCoordinateCellDensityMajorant ρ center h) v a ≤
          (C * D * μ.real (closedCoordinateCell center h)) * h⁻¹ ^ a := by
    have hle : A a ≤ C := Finset.single_le_sum (fun j _ => (hApos j).le)
      (Finset.mem_range.mpr ha)
    exact ((hA a).2 μ ρ hρ center h D hh hD hfinite
      (fun j hj x => hder j (lt_of_le_of_lt hj ha) x) v hv).trans
        (by gcongr)
  have hbnd := parameterDirectionalDensityCost_le_inverse_scale μ
    (complexCoordinateCellDensityMajorant ρ center h) v hh hb hb1 hc hκ
      (by positivity) hder' q
  exact hbnd.trans_eq (by ring)

end HighDimensionalNeumannPolya
