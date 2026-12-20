module

public import HighDimensionalNeumannPolya.WholeSpaceCutoffIndex
public import HighDimensionalNeumannPolya.MultiplierNumericalCoercivity

/-!
Exact integral identification of the full-space cutoff form, including
the weak product gradient. This is the manuscript's form on all `H¹`
inputs, expressed through their almost-everywhere representatives.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem openL2_norm_sq_integrable (w : L2 Ω) :
    Integrable (fun x => ‖w x‖ ^ 2) (volume.restrict (Ω : Set (Point d))) := by
  have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) w w).re
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h

theorem positiveForm_eq_integral (p : ℝ) (u : Sobolev Ω) :
    positiveForm p u =
      ∫ x in (Ω : Set (Point d)),
        p * ‖value Ω u x‖ ^ 2 - ∑ i : Fin d, ‖gradient Ω u i x‖ ^ 2 := by
  have hvalue : (mass u u).re = ‖value Ω u‖ ^ 2 := by
    change RCLike.re (inner ℂ (value Ω u) (value Ω u)) = _
    rw [inner_self_eq_norm_sq]
  have hgradient : (energy u u).re = ∑ i : Fin d, ‖gradient Ω u i‖ ^ 2 := by
    change RCLike.re (inner ℂ (gradient Ω u) (gradient Ω u)) = _
    rw [inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  have hsum : Integrable (fun x => ∑ i : Fin d, ‖gradient Ω u i x‖ ^ 2)
      (volume.restrict (Ω : Set (Point d))) :=
    integrable_finsetSum _ (fun i _ => openL2_norm_sq_integrable (gradient Ω u i))
  rw [positiveForm, hvalue, hgradient,
    integral_sub ((openL2_norm_sq_integrable (value Ω u)).const_mul p) hsum,
    integral_const_mul, integral_finsetSum _ (fun i _ =>
      openL2_norm_sq_integrable (gradient Ω u i))]
  simp only [l2_norm_sq_integral]

theorem wholeSpaceCutoffTrialLinear_value_coeFn
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (u : Sobolev (⊤ : Opens (Point d))) :
    value Ω (wholeSpaceCutoffTrialLinear hf hL u) =ᵐ[
      volume.restrict (Ω : Set (Point d))]
      fun x => (f x : ℂ) * value ⊤ u x := by
  rw [wholeSpaceCutoffTrialLinear_value]
  filter_upwards [(spatialCutoffValueSymbol hf).operator_coeFn
    (volume.restrict (Ω : Set (Point d))) (openRestrictionLinear le_top (value ⊤ u)),
    openRestrictionValue_coeFn le_top (value ⊤ u)] with x ha hb
  change _ = (f x : ℂ) * openRestrictionLinear le_top (value ⊤ u) x at ha
  change openRestrictionLinear le_top (value ⊤ u) x = value ⊤ u x at hb
  exact ha.trans (congrArg (fun z => (f x : ℂ) * z) hb)

theorem wholeSpaceCutoffTrialLinear_gradient_coeFn
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (u : Sobolev (⊤ : Opens (Point d))) (i : Fin d) :
    gradient Ω (wholeSpaceCutoffTrialLinear hf hL u) i =ᵐ[
      volume.restrict (Ω : Set (Point d))]
      fun x => (f x : ℂ) * gradient ⊤ u i x +
        (_root_.gradient f x i : ℂ) * value ⊤ u x := by
  rw [wholeSpaceCutoffTrialLinear_gradient]
  let A := (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
    (openRestrictionLinear le_top (gradient ⊤ u i))
  let B := (spatialCutoffDerivativeSymbol hf hL i).operator
    (volume.restrict (Ω : Set (Point d))) (openRestrictionLinear le_top (value ⊤ u))
  filter_upwards [Lp.coeFn_add A B,
    (spatialCutoffValueSymbol hf).operator_coeFn (volume.restrict (Ω : Set (Point d)))
      (openRestrictionLinear le_top (gradient ⊤ u i)),
    (spatialCutoffDerivativeSymbol hf hL i).operator_coeFn
      (volume.restrict (Ω : Set (Point d))) (openRestrictionLinear le_top (value ⊤ u)),
    openRestrictionValue_coeFn le_top (gradient ⊤ u i),
    openRestrictionValue_coeFn le_top (value ⊤ u)] with x hab ha hb hga hva
  change (A + B) x = _ at hab ⊢
  rw [hab, Pi.add_apply]
  change A x = (f x : ℂ) * openRestrictionLinear le_top (gradient ⊤ u i) x at ha
  change B x = (_root_.gradient f x i : ℂ) * openRestrictionLinear le_top (value ⊤ u) x at hb
  change openRestrictionLinear le_top (gradient ⊤ u i) x = gradient ⊤ u i x at hga
  change openRestrictionLinear le_top (value ⊤ u) x = value ⊤ u x at hva
  rw [ha, hb, hga, hva]

theorem wholeSpaceCutoffForm_eq_integral
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (p : ℝ) (u : Sobolev (⊤ : Opens (Point d))) :
    wholeSpaceCutoffForm hf hL p u =
      ∫ x in (Ω : Set (Point d)),
        p * ‖(f x : ℂ) * value ⊤ u x‖ ^ 2 -
          ∑ i : Fin d, ‖(f x : ℂ) * gradient ⊤ u i x +
            (_root_.gradient f x i : ℂ) * value ⊤ u x‖ ^ 2 := by
  rw [wholeSpaceCutoffForm, positiveForm_eq_integral]
  apply integral_congr_ae
  filter_upwards [wholeSpaceCutoffTrialLinear_value_coeFn hf hL u,
    ae_all_iff.mpr (fun i => wholeSpaceCutoffTrialLinear_gradient_coeFn hf hL u i)]
    with x hv hg
  rw [hv]
  exact congrArg (fun z => p * ‖(f x : ℂ) * value ⊤ u x‖ ^ 2 - z)
    (Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hg i))

end HighDimensionalNeumannPolya
