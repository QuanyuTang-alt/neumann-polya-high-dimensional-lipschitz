module

public import HighDimensionalNeumannPolya.ParameterSlice
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Free diagonal entries in a slice. Every real level of the unsquared
denominator lies on a sphere, so poles are null even before restricting
to the compact parameter support. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

namespace ParameterSlice
variable {n d : ℕ} (s : ParameterSlice d n)

theorem law_integral (f : ParameterSpace n → ℝ) :
    (∫ x, f x ∂s.law) = ∫ x, s.density x * f x := by
  change (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (s.density x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    s.density_smooth.continuous.measurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (s.density_nonneg _), smul_eq_mul]

def freeSymbol (p : ℝ) (y : Point d) (x : ParameterSpace n) : ℂ :=
  (s.eig * physicalFrozenD s.ε s.t (s.shift x) y ^ 2 + p : ℝ)

theorem freeSymbol_continuous (p : ℝ) (y : Point d) :
    Continuous (s.freeSymbol p y) := by
  unfold freeSymbol physicalFrozenD shift
  fun_prop

theorem frozenD_sphere (y : Point d) (x : ParameterSpace n) :
    physicalFrozenD s.ε s.t (s.shift x) y =
      physicalFrozenD s.ε s.t s.r y + ‖x + s.project y‖^2 - ‖s.project y‖^2 := by
  have he := s.project_inner x 0 y
  simp only [shift, map_zero, add_zero, inner_add_right] at he
  rw [real_inner_comm y (s.ζ x), real_inner_comm s.r (s.ζ x)] at he
  unfold physicalFrozenD shift
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_right, s.ζ.norm_map]
  linarith

theorem frozenD_ae_ne [Nontrivial (ParameterSpace n)] (y : Point d) (c : ℝ) :
    ∀ᵐ x : ParameterSpace n, physicalFrozenD s.ε s.t (s.shift x) y ≠ c := by
  let r := Real.sqrt (c - physicalFrozenD s.ε s.t s.r y + ‖s.project y‖^2)
  have h : ∀ᵐ x : ParameterSpace n, x ∉ Metric.sphere (-(s.project y)) r :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using (Measure.addHaar_sphere (volume : Measure (ParameterSpace n))
      (-(s.project y)) r))
  filter_upwards [h] with x hx
  intro he
  apply hx
  rw [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add]
  rw [s.frozenD_sphere] at he
  dsimp only [r]
  rw [show c - physicalFrozenD s.ε s.t s.r y + ‖s.project y‖^2 = ‖x+s.project y‖^2 by
    linarith, Real.sqrt_sq (norm_nonneg _)]

theorem freeSymbol_ae_ne [Nontrivial (ParameterSpace n)] (p : ℝ) (y : Point d) :
    ∀ᵐ x : ParameterSpace n, s.freeSymbol p y x ≠ 0 := by
  filter_upwards [s.frozenD_ae_ne y (Real.sqrt (-p/s.eig)),
    s.frozenD_ae_ne y (-Real.sqrt (-p/s.eig))] with x hx hy
  intro he
  have hr := Complex.ofReal_eq_zero.mp he
  have heig : 0 < s.eig := lt_of_lt_of_le (by norm_num) s.heig
  have hs : -p/s.eig = physicalFrozenD s.ε s.t (s.shift x) y ^ 2 :=
    (div_eq_iff heig.ne').mpr (by linarith only [hr])
  rw [hs, Real.sqrt_sq_eq_abs] at hx hy
  rcases le_total 0 (physicalFrozenD s.ε s.t (s.shift x) y) with h|h
  · exact hx (abs_of_nonneg h).symm
  · exact hy (by rw [abs_of_nonpos h, neg_neg])

end ParameterSlice
end HighDimensionalNeumannPolya
