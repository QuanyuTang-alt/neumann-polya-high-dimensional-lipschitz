module

public import HighDimensionalNeumannPolya.RetainedCoefficientTraceApproximation

/-!
Joint scalar-symbol measurability and the genuine coefficient traces
under Haar averaging. Trace class and free-integral measurability are
established separately before subtracting them.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem continuous_frameScalarValue (ε : ℝ≥0) (t : ℝ) (r : Point d)
    {F : (Fin 5 → ℝ) → ℝ} (hF : Continuous F) :
    Continuous (fun z : OrthogonalFrame d × Point d =>
      framePhysicalScalarPullback ε t r F z.1 (physicalMomentum z.2)) := by
  have hp : Continuous (physicalMomentum (d := d)) := by unfold physicalMomentum; fun_prop
  have hu : Continuous (fun z : OrthogonalFrame d × Point d =>
      frameIsometry z.1 (physicalMomentum z.2)) :=
    (continuous_subtype_val.comp continuous_fst).clm_apply (hp.comp continuous_snd)
  exact hF.comp ((contDiff_physicalScalarCoordinates ε ((d : ℝ) / 2) t r).continuous.comp hu)

theorem frameCompactScalarSymbol_joint_measurable (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Measurable (fun z : OrthogonalFrame d × Point d =>
      (frameCompactScalarSymbol ε t r F hF hc z.1).symbol z.2) :=
  (Complex.continuous_ofReal.comp (continuous_frameScalarValue ε t r hF.continuous)).measurable

theorem frameCompactScalarSymbol_weaklyMeasurable (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      (frameCompactScalarSymbol ε t r F hF hc U).operator volume) := by
  intro f g
  let J (z : OrthogonalFrame d × Point d) : ℂ :=
    ⟪f z.2, (frameCompactScalarSymbol ε t r F hF hc z.1).symbol z.2 * g z.2⟫_ℂ
  have hm : Measurable J :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).inner
      ((frameCompactScalarSymbol_joint_measurable ε t r F hF hc).mul
        ((Lp.stronglyMeasurable g).measurable.comp measurable_snd))
  have hi : Measurable (fun U : OrthogonalFrame d => ∫ ξ : Point d, J (U, ξ)) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have he (U : OrthogonalFrame d) :
      ⟪f, (frameCompactScalarSymbol ε t r F hF hc U).operator volume g⟫_ℂ =
        ∫ ξ : Point d, J (U, ξ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(frameCompactScalarSymbol ε t r F hF hc U).operator_coeFn volume g]
      with ξ hξ
    rw [hξ]
  simp_rw [he]
  exact hi

theorem SmoothAngularRadialWeight.symbol_joint_continuous
    (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (r : Point d) (v : ℝ) :
    Continuous (fun z : OrthogonalFrame d × Point d =>
      (w.symbol ε r v z.1).symbol z.2) := by
  have hr : Continuous (fun z : OrthogonalFrame d × Point d =>
      (w.radial.profile (shellX d v z.2) : ℂ)) :=
    Complex.continuous_ofReal.comp (w.radial.smooth.continuous.comp
      ((by unfold shellX physicalMomentum; fun_prop : Continuous (shellX d v)).comp continuous_snd))
  have ha := Complex.continuous_ofReal.comp
    (continuous_frameAngularValue ε r w.angular.continuous)
  exact hr.mul ha

theorem scalarFrameWord_joint_continuous (ε : ℝ≥0) (r : Point d) (v : ℝ)
    (as : List SourceFrameCompactLetter) :
    Continuous (fun z : OrthogonalFrame d × Point d =>
      scalarFrameWord ε r v as z.1 z.2) := by
  induction as with
  | nil => exact continuous_const
  | cons a as ih => exact (a.weight.symbol_joint_continuous ε r v).mul ih

theorem weaklyMeasurable_sourceFrameCompactWord (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List SourceFrameCompactLetter) :
    WeaklyMeasurableOperators (sourceFrameCompactWordOperator Ω v τ hτ ε r as) := by
  apply WeaklyMeasurableOperators.list_prod
  intro a _
  exact (a.weight.symbol_weaklyMeasurable ε r v).mul
    (WeaklyMeasurableOperators.const (a.kind.operator Ω τ hτ))

theorem sourceFrameCoefficientRelativeTrace_aestronglyMeasurable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter)
    (m : OrthogonalFrame d → BoundedSymbol (Point d))
    (hm : WeaklyMeasurableOperators (fun U => (m U).operator volume))
    (hjoint : Measurable (fun z : OrthogonalFrame d × Point d => (m z.1).symbol z.2))
    (hcut : ∀ U ξ, (m U).symbol ξ * (a.weight.symbol ε r v U).symbol ξ = (m U).symbol ξ) :
    AEStronglyMeasurable (fun U =>
      sourceFrameCoefficientRelativeTrace Ω v τ hτ ε r a (m U) (b :: as) U)
      (frameAverage d) := by
  have hword (U : OrthogonalFrame d) : (m U).operator volume *
      sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: b :: as) U =
        (m U).operator volume * a.kind.operator Ω τ hτ *
          sourceFrameCompactWordOperator Ω v τ hτ ε r (b :: as) U := by
    have hop : (m U).operator volume * (a.weight.symbol ε r v U).operator volume =
        (m U).operator volume := by
      rw [← boundedSymbolMul_operator]
      exact BoundedSymbol.operator_eq_of_symbol_eq _ volume (m U) (hcut U)
    change (m U).operator volume * ((a.weight.symbol ε r v U).operator volume *
      a.kind.operator Ω τ hτ * sourceFrameCompactWordOperator Ω v τ hτ ε r (b :: as) U) = _
    rw [← mul_assoc, ← mul_assoc, hop]
  have hclass (U : OrthogonalFrame d) : IsTraceClass ((m U).operator volume *
      a.kind.operator Ω τ hτ * sourceFrameCompactWordOperator Ω v τ hτ ε r (b :: as) U) := by
    rw [← hword U]
    exact (sourceFrameCompactWord_isTraceClass_of_length Ω hfinite v hτ ε r _
      (by simp only [List.length_cons]; omega) U).comp_left _
  have ht := ((hm.mul (WeaklyMeasurableOperators.const (a.kind.operator Ω τ hτ))).mul
    (weaklyMeasurable_sourceFrameCompactWord Ω v hτ ε r (b :: as))).trace
      (frameAverage d) (Filter.Eventually.of_forall hclass)
  have hj := hjoint.mul (scalarFrameWord_joint_continuous ε r v (b :: as)).measurable
  have hi : Measurable (fun U : OrthogonalFrame d =>
      ∫ ξ : Point d, (m U).symbol ξ * scalarFrameWord ε r v (b :: as) U ξ) :=
    hj.stronglyMeasurable.integral_prod_right'.measurable
  exact ht.sub (hi.aestronglyMeasurable.const_mul
    (sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters (a :: b :: as))))

end HighDimensionalNeumannPolya
