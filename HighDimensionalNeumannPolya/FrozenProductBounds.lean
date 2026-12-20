module

public import HighDimensionalNeumannPolya.FrozenProductLaw
public import HighDimensionalNeumannPolya.ComplexCellDensityCost

/-! Bounds on all directional densities used for the strips. The
constant depends only on the fixed block dimension and orders. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff NNReal ENNReal
namespace HighDimensionalNeumannPolya

variable (ι : Type*) [Fintype ι]

theorem equalWidthDensity_support {r : ℝ} (hr : 0 < r) :
    tsupport (equalWidthDensity ι r) ⊆ closedCoordinateCell 0 (r/2) := by
  refine closure_minimal (fun x hx i => ?_) (closedCoordinateCell_isClosed _ _)
  rw [PiLp.zero_apply, sub_zero]
  exact frozenProduct_support (fun _ => hr) hx i

theorem equalWidthDensity_norm (j : ℕ) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ j (equalWidthDensity ι r) x‖ =
      r⁻¹ ^ (Fintype.card ι + j) * ‖iteratedFDeriv ℝ j (equalWidthDensity ι 1) (r⁻¹ • x)‖ := by
  have hf : ContDiff ℝ j (equalWidthDensity ι 1) :=
    (frozenProduct_smooth _).of_le (by simp)
  have hc : ContDiff ℝ j (fun y => equalWidthDensity ι 1 (r⁻¹ • y)) :=
    hf.comp (contDiff_id.const_smul _)
  rw [equalWidthDensity_scaling ι r, iteratedFDeriv_const_smul_apply' (hc.contDiffAt),
    iteratedFDeriv_comp_const_smul _ hf, smul_smul, ← pow_add, norm_smul,
    Real.norm_of_nonneg (by positivity)]

theorem equalWidthDensity_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ ι,
      ‖iteratedFDeriv ℝ j (equalWidthDensity ι r) x‖ ≤
        C * r⁻¹ ^ (Fintype.card ι + j) := by
  have hc : HasCompactSupport (equalWidthDensity ι 1) :=
    frozenProduct_compact (fun _ => zero_lt_one)
  obtain ⟨M, hM⟩ := (hc.iteratedFDeriv j).exists_bound_of_continuous
    ((frozenProduct_smooth _).continuous_iteratedFDeriv (by simp))
  refine ⟨|M|+1, by positivity, ?_⟩
  intro r hr x
  rw [equalWidthDensity_norm ι j hr, mul_comm (|M|+1)]
  exact mul_le_mul_of_nonneg_left ((hM _).trans ((le_abs_self M).trans
    (le_add_of_nonneg_right zero_le_one))) (by positivity)

theorem equalWidthDensity_scale_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ j < 4, ∀ x : EuclideanSpace ℝ ι,
        ‖iteratedFDeriv ℝ j (equalWidthDensity ι r) x‖ ≤
          C * r⁻¹ ^ (Fintype.card ι + 3) * h⁻¹ ^ j := by
  choose B hB hb using equalWidthDensity_bound ι
  let C := ∑ j ∈ Finset.range 4, B j
  have hC : 0 < C := Finset.sum_pos (fun j _ => hB j) (by simp)
  refine ⟨C, hC, ?_⟩
  intro r hr hr' h hh hh' j hj x
  have hBC : B j ≤ C := Finset.single_le_sum (f := B) (fun i _ => (hB i).le)
    (Finset.mem_range.mpr hj)
  refine (hb j r hr x).trans ?_
  have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr'
  have h2 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh'
  exact (mul_le_mul hBC (pow_le_pow_right₀ h1 (by omega :
    Fintype.card ι + j ≤ Fintype.card ι + 3)) (by positivity) hC.le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2))

theorem equalWidthDensity_strip_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ x v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 → ∀ h b c κ : ℝ,
        0 < h → h ≤ 1 → 0 < b → b ≤ 1 → 0 < c → c*h ≤ κ → ∀ q : ℕ,
        parameterDirectionalDensityCost volume
          (complexCoordinateCellDensityMajorant (equalWidthDensity ι r) x h) v κ (b*h) q ≤
        C * r⁻¹ ^ (Fintype.card ι + 3) * volume.real (closedCoordinateCell x h) *
          (c*b)⁻¹ ^ q * h⁻¹ ^ (2*q) := by
  obtain ⟨A, hA, ha⟩ := equalWidthDensity_scale_bound ι
  obtain ⟨B, hB, hb⟩ := exists_complexCellMajorant_inverse_scale_cost_bound (ι := ι)
  refine ⟨B*A, mul_pos hB hA, ?_⟩
  intro r hr hr' x v hv h b c κ hh hh' hbp hb1 hc hκ q
  rw [mul_assoc B A]
  exact hb volume (equalWidthDensity ι r) (frozenProduct_smooth _) x v hv h _ b c κ
    hh (by positivity) hbp hb1 hc hκ (closedCoordinateCell_compact x hh.le).measure_lt_top
    (ha r hr hr' h hh hh') q

end HighDimensionalNeumannPolya
