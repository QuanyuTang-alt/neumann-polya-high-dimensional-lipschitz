module

public import HighDimensionalNeumannPolya.AngularWeakTrace
public import HighDimensionalNeumannPolya.RadialAngularVariation
public import HighDimensionalNeumannPolya.EuclideanSphereAveraging
public import HighDimensionalNeumannPolya.WeakOperatorTraceAverage

/-!
The actual Haar mean of the angular multiplier, its exact radial
description, and weak averaging on the genuine free L2 space.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem norm_integral_frameAngularValue_le (ε : ℝ≥0) (r ξ : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    ‖∫ U, frameAngularValue ε r a U ξ ∂frameAverage d‖ ≤ ‖a‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := frameAverage d)
    (Filter.Eventually.of_forall fun U => a.norm_coe_le_norm
      (angularParameters ε r (frameIsometry U (physicalMomentum ξ))))
  simpa only [probReal_univ, mul_one, frameAngularValue, angularProfile] using h

def averagedFrameAngularSymbol (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) : BoundedSymbol (Point d) where
  symbol ξ := (∫ U, frameAngularValue ε r a U ξ ∂frameAverage d : ℝ)
  measurable := by
    have hm := (continuous_frameAngularValue ε r a.continuous).measurable.stronglyMeasurable
    exact Complex.continuous_ofReal.measurable.comp hm.integral_prod_left'.measurable
  bound := ⟨‖a‖, norm_nonneg a⟩
  norm_le ξ := by
    rw [Complex.norm_real]
    exact norm_integral_frameAngularValue_le ε r ξ a

theorem integral_frameAngularValue_eq_radial (hd : 0 < d)
    (ε : ℝ≥0) (r ξ : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    (∫ U, frameAngularValue ε r a U ξ ∂frameAverage d) =
      radialAngularMean ε r a (shellX d 0 ξ) := by
  have h := integral_frame_radial_measurable hd (angularProfile ε r a)
    (continuous_angularProfile ε r a.continuous).measurable (physicalMomentum ξ)
  have hs : Real.sqrt ((d : ℝ) / 2 - shellX d 0 ξ) = ‖physicalMomentum ξ‖ := by
    rw [shellX, add_zero, sub_sub_cancel]
    exact Real.sqrt_sq (norm_nonneg _)
  simpa only [frameAngularValue, radialAngularMean, sphereAngularMean, hs] using h

theorem averagedFrameAngularSymbol_radial (hd : 0 < d)
    (ε : ℝ≥0) (r ξ : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    (averagedFrameAngularSymbol ε r a).symbol ξ =
      (radialAngularMean ε r a (shellX d 0 ξ) : ℂ) := by
  change (↑(∫ U, frameAngularValue ε r a U ξ ∂frameAverage d) : ℂ) = _
  rw [integral_frameAngularValue_eq_radial hd]

theorem integrable_frameAngularValue_mul (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {h : Point d → ℂ}
    (hm : Measurable h) (hi : Integrable h) :
    Integrable (fun z : OrthogonalFrame d × Point d =>
      (frameAngularValue ε r a z.1 z.2 : ℂ) * h z.2)
        ((frameAverage d).prod volume) := by
  have hmeas := (Complex.continuous_ofReal.comp
    (continuous_frameAngularValue ε r a.continuous)).measurable.mul
      (hm.comp measurable_snd)
  apply ((hi.norm.comp_snd (frameAverage d)).const_mul ‖a‖).mono'
    hmeas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  change ‖(frameAngularValue ε r a z.1 z.2 : ℂ) * h z.2‖ ≤ _
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _)

theorem integral_frameAngularValue_mul (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {h : Point d → ℂ}
    (hm : Measurable h) (hi : Integrable h) :
    Integrable (fun U => ∫ ξ : Point d,
      (frameAngularValue ε r a U ξ : ℂ) * h ξ) (frameAverage d) ∧
      (∫ U, (∫ ξ : Point d, (frameAngularValue ε r a U ξ : ℂ) * h ξ)
        ∂frameAverage d) =
          ∫ ξ : Point d, (averagedFrameAngularSymbol ε r a).symbol ξ * h ξ := by
  have hj := integrable_frameAngularValue_mul ε r a hm hi
  refine ⟨hj.integral_prod_left, ?_⟩
  rw [integral_integral_swap hj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [integral_mul_const, integral_complex_ofReal]
    rfl

theorem inner_frameAngularSymbol_integral (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (f g : FreeL2 d) :
    (∫ U, ⟪f, (frameAngularSymbol ε r a U).operator volume g⟫_ℂ
      ∂frameAverage d) =
        ⟪f, (averagedFrameAngularSymbol ε r a).operator volume g⟫_ℂ := by
  let F (z : OrthogonalFrame d × Point d) : ℂ :=
    (frameAngularValue ε r a z.1 z.2 : ℂ) * ⟪f z.2, g z.2⟫_ℂ
  have hm : Measurable F :=
    (Complex.continuous_ofReal.comp
      (continuous_frameAngularValue ε r a.continuous)).measurable.mul
        (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).inner
          ((Lp.stronglyMeasurable g).measurable.comp measurable_snd))
  have hi : Integrable F ((frameAverage d).prod volume) := by
    apply (((L2.integrable_inner (𝕜 := ℂ) f g).norm.comp_snd
      (frameAverage d)).const_mul ‖a‖).mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    dsimp only [F]
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _)
  have he (U : OrthogonalFrame d) :
      ⟪f, (frameAngularSymbol ε r a U).operator volume g⟫_ℂ =
        ∫ ξ : Point d, F (U, ξ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(frameAngularSymbol ε r a U).operator_coeFn volume g] with ξ hξ
    rw [hξ]
    change ⟪f ξ, (frameAngularValue ε r a U ξ : ℂ) • g ξ⟫_ℂ = _
    rw [inner_smul_right]
  rw [L2.inner_def]
  simp_rw [he]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [(averagedFrameAngularSymbol ε r a).operator_coeFn volume g] with ξ hξ
  rw [hξ]
  change (∫ U, (frameAngularValue ε r a U ξ : ℂ) * ⟪f ξ, g ξ⟫_ℂ
    ∂frameAverage d) =
      ⟪f ξ, (↑(∫ U, frameAngularValue ε r a U ξ ∂frameAverage d) : ℂ) • g ξ⟫_ℂ
  rw [integral_mul_const, integral_complex_ofReal, inner_smul_right]

theorem trace_frameAngularSymbol_integral (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (T : FreeL2 d →L[ℂ] FreeL2 d) (hT : IsTraceClass T) :
    Integrable (fun U => operatorTrace ((frameAngularSymbol ε r a U).operator volume * T))
      (frameAverage d) ∧
      (∫ U, operatorTrace ((frameAngularSymbol ε r a U).operator volume * T)
        ∂frameAverage d) =
          operatorTrace ((averagedFrameAngularSymbol ε r a).operator volume * T) :=
  weakOperatorAverage_trace (OrthogonalFrame d) (frameAverage d)
    (fun U => (frameAngularSymbol ε r a U).operator volume)
    ((averagedFrameAngularSymbol ε r a).operator volume) T hT
    (measurable_frameAngularSymbol_inner ε r a) (norm_nonneg a)
    (fun U => (frameAngularSymbol ε r a U).norm_operator_le volume)
    (inner_frameAngularSymbol_integral ε r a)

end HighDimensionalNeumannPolya
