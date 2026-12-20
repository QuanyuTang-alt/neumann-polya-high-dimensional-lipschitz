module

public import HighDimensionalNeumannPolya.FrequencyWeight
public import HighDimensionalNeumannPolya.FrequencyProjection

/-! Almost-everywhere arithmetic for actual coefficient vectors. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal BigOperators InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ} {R : ℝ≥0}

theorem coefficient_add_coeFn (f g : frequencySpace (d := d) R) :
    (f + g).val =ᵐ[volume] fun ξ => f.val ξ + g.val ξ :=
  Lp.coeFn_add f.val g.val

theorem coefficient_sub_coeFn (f g : frequencySpace (d := d) R) :
    (f - g).val =ᵐ[volume] fun ξ => f.val ξ - g.val ξ :=
  Lp.coeFn_sub f.val g.val

theorem coefficient_smul_coeFn (c : ℂ) (f : frequencySpace (d := d) R) :
    (c • f).val =ᵐ[volume] fun ξ => c * f.val ξ :=
  Lp.coeFn_smul c f.val

theorem coefficient_sum_coeFn {ι : Type*} (s : Finset ι)
    (f : ι → frequencySpace (d := d) R) :
    (∑ i ∈ s, f i).val =ᵐ[volume] fun ξ => ∑ i ∈ s, (f i).val ξ := by
  change (coefficientInclusion R (∑ i ∈ s, f i) : Point d → ℂ) =ᵐ[volume] _
  rw [map_sum]
  exact Lp.coeFn_fun_finsetSum s (fun i => (f i).val)

theorem re_inner_real_mul (a : ℝ) (z : ℂ) :
    (inner ℂ z ((a : ℂ) * z)).re = a * ‖z‖ ^ 2 := by
  rw [RCLike.inner_apply]
  calc
    _ = ((a : ℂ) * ((starRingEnd ℂ) z * z)).re := by
      congr 1
      ring
    _ = _ := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]

theorem coefficient_symbol_inner_integrable
    (T : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R)
    (a : Point d → ℝ) (f : frequencySpace (d := d) R)
    (hT : (T f).val =ᵐ[volume] fun ξ => (a ξ : ℂ) * f.val ξ) :
    Integrable (fun ξ => a ξ * ‖f.val ξ‖ ^ 2) := by
  refine (L2.integrable_inner (𝕜 := ℂ) f.val (T f).val).re.congr ?_
  filter_upwards [hT] with ξ hξ
  rw [hξ]
  exact re_inner_real_mul _ _

theorem coefficient_symbol_inner_eq_integral
    (T : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R)
    (a : Point d → ℝ) (f : frequencySpace (d := d) R)
    (hT : (T f).val =ᵐ[volume] fun ξ => (a ξ : ℂ) * f.val ξ) :
    (⟪f, T f⟫_ℂ).re = ∫ ξ, a ξ * ‖f.val ξ‖ ^ 2 := by
  change RCLike.re ⟪f.val, (T f).val⟫_ℂ = _
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f.val (T f).val)]
  apply integral_congr_ae
  filter_upwards [hT] with ξ hξ
  rw [hξ]
  exact re_inner_real_mul _ _

theorem coefficient_norm_sq_integrable (f : frequencySpace (d := d) R) :
    Integrable (fun ξ => ‖f.val ξ‖ ^ 2) := by
  simpa only [one_mul] using
    coefficient_symbol_inner_integrable (ContinuousLinearMap.id ℂ _) (fun _ => 1) f
      (Filter.Eventually.of_forall fun ξ => by simp)

theorem coefficient_norm_sq_integral (f : frequencySpace (d := d) R) :
    (∫ ξ, ‖f.val ξ‖ ^ 2) = ‖f‖ ^ 2 := by
  have he := coefficient_symbol_inner_eq_integral (ContinuousLinearMap.id ℂ _)
    (fun _ => 1) f (Filter.Eventually.of_forall fun ξ => by simp)
  simp only [ContinuousLinearMap.id_apply, one_mul] at he
  change RCLike.re ⟪f, f⟫_ℂ = _ at he
  exact he.symm.trans (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

end HighDimensionalNeumannPolya.ComplexNeumann
