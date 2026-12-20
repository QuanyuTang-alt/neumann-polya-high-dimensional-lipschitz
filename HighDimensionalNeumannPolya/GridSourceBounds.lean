module

public import HighDimensionalNeumannPolya.GridSource

/-! Bounds for the L¹ costs including the vector coefficient. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

theorem sum_coordinate_norm_le {d : ℕ} (y : Point d) :
    ∑ j, ‖y j‖ ≤ Real.sqrt d * ‖y‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun _ : Fin d => (1 : ℝ)) (fun j => ‖y j‖)
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← PiLp.norm_sq_eq_of_L2,Real.sqrt_sq (norm_nonneg _)] using h

namespace GridSource
variable {d : ℕ} (D : GridSource d)

theorem error_le :
    (∫ x, ‖D.p x - positionIndicator D.Ω x‖) + 8*D.S ≤ D.price := by
  have hq : 0 ≤ ∫ x, ‖D.q x‖ := integral_nonneg fun _ => norm_nonneg _
  have hv : 0 ≤ ∫ x, ‖spatialCutoffQ1 D.Ω D.f x‖ := integral_nonneg fun _ => norm_nonneg _
  linarith only [D.costs,hq,hv]

theorem plateau_le : (∫ x, ‖D.p x - D.plateau x‖) ≤ D.price := by
  have hi := integrable_positionIndicator D.Ω D.fin
  have h := integral_mono (D.int_p.sub D.int_plateau).norm
    (((D.int_p.sub hi).norm).add (hi.sub D.int_plateau).norm)
    (fun x => norm_sub_le_norm_sub_add_norm_sub (D.p x) (positionIndicator D.Ω x) (D.plateau x))
  simp only [Pi.add_apply] at h
  rw [integral_add (D.int_p.sub hi).norm (hi.sub D.int_plateau).norm] at h
  exact h.trans ((add_le_add le_rfl (plateau_distance_bound D.Ω D.fin le_rfl)).trans D.error_le)

theorem q_le : (∫ x, ‖D.q x‖) ≤ D.price := by
  have he : 0 ≤ ∫ x, ‖D.p x - positionIndicator D.Ω x‖ := integral_nonneg fun _ => norm_nonneg _
  have hv : 0 ≤ ∫ x, ‖spatialCutoffQ1 D.Ω D.f x‖ := integral_nonneg fun _ => norm_nonneg _
  linarith only [D.costs,he,hv,D.S_nonneg]

theorem r_le : ∑ i, (∫ x, ‖D.r i x‖) ≤ Real.sqrt d * D.price := by
  have he : 0 ≤ ∫ x, ‖D.p x - positionIndicator D.Ω x‖ := integral_nonneg fun _ => norm_nonneg _
  have hq : 0 ≤ ∫ x, ‖D.q x‖ := integral_nonneg fun _ => norm_nonneg _
  have h : (∫ x, ‖spatialCutoffQ1 D.Ω D.f x‖) ≤ D.price := by
    linarith only [D.costs,he,hq,D.S_nonneg]
  have hi := (D.cut.coefficients_integrable_and_small D.fin D.nonneg).2.2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  rw [← integral_const_mul,← integral_finsetSum _ (fun i _ => (D.int_r i).norm)]
  apply integral_mono (integrable_finsetSum _ (fun i _ => (D.int_r i).norm)) (hi.norm.const_mul _)
  intro x
  simpa only [r,spatialCutoffQ1Symbol,Complex.norm_real] using sum_coordinate_norm_le
    (spatialCutoffQ1 D.Ω D.f x)

end GridSource
end HighDimensionalNeumannPolya
