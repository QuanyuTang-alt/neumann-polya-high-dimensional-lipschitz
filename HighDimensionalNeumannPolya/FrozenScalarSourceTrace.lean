module

public import HighDimensionalNeumannPolya.ScalarSourceTrace
public import HighDimensionalNeumannPolya.GaussianFrozenErrorWeight

/-!
Literal radial source words with the five scalar coordinates frozen at
the Gaussian variable. The radial coordinate remains `s`, independently
of the frozen shift and denominator. Joint measurability gives the
genuine trace and classical integral under the actual Gaussian measure.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

section GeneralParameter

variable {α β : Type*} [MeasurableSpace α]

theorem boundedSymbol_weaklyMeasurable_of_joint
    (f : α → BoundedSymbol (Point d))
    (hf : Measurable (fun z : α × Point d => (f z.1).symbol z.2)) :
    WeaklyMeasurableOperators (fun x => (f x).operator volume) := by
  intro u v
  let J (z : α × Point d) : ℂ := ⟪u z.2, (f z.1).symbol z.2 * v z.2⟫_ℂ
  have hm : Measurable J :=
    ((Lp.stronglyMeasurable u).measurable.comp measurable_snd).inner
      (hf.mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
  have hi : Measurable (fun x : α => ∫ ξ : Point d, J (x, ξ)) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have he (x : α) : ⟪u, (f x).operator volume v⟫_ℂ =
      ∫ ξ : Point d, J (x, ξ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(f x).operator_coeFn volume v] with ξ hξ
    rw [hξ]
  simp_rw [he]
  exact hi

theorem scalarSourceFreeValue_parameter_joint_measurable
    (xs : List β) (f : α → β → BoundedSymbol (Point d))
    (hj : ∀ x ∈ xs, Measurable (fun z : α × Point d => (f z.1 x).symbol z.2)) :
    Measurable (fun z : α × Point d => scalarSourceFreeValue xs (f z.1) z.2) := by
  induction xs with
  | nil => exact measurable_const
  | cons x xs ih =>
    exact (hj x List.mem_cons_self).mul
      (ih (fun q hq => hj q (List.mem_cons_of_mem x hq)))

theorem scalarSourceRelativeTrace_parameter_aestronglyMeasurable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (xs : List β) (hn : 2 ≤ xs.length)
    (f : α → β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hj : ∀ x ∈ xs, Measurable (fun z : α × Point d => (f z.1 x).symbol z.2))
    (hC : ∀ y x, x ∈ xs → ∀ ξ,
      (C.symbol v).symbol ξ * (f y x).symbol ξ = (f y x).symbol ξ)
    (μ : Measure α) :
    AEStronglyMeasurable (fun y => scalarSourceRelativeTrace Ω τ hτ xs (f y) k) μ := by
  have hw : WeaklyMeasurableOperators (fun y =>
      scalarSourceWordOperator Ω τ hτ xs (f y) k) := by
    apply WeaklyMeasurableOperators.list_prod
    intro x hx
    exact (boundedSymbol_weaklyMeasurable_of_joint _ (hj x hx)).mul
      (WeaklyMeasurableOperators.const ((k x).operator Ω τ hτ))
  have ht := hw.trace μ (Filter.Eventually.of_forall fun y =>
    scalarSourceWordOperator_isTraceClass Ω hfinite v τ hτ C xs hn (f y) k
      (fun x hx => hC y x hx))
  have hm := scalarSourceFreeValue_parameter_joint_measurable xs f hj
  have hi : Measurable (fun y : α => ∫ ξ, scalarSourceFreeValue xs (f y) ξ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact ht.sub (hi.aestronglyMeasurable.const_mul _)

end GeneralParameter

def frozenScalarCoordinates (ε : ℝ≥0) (t : ℝ) (r y : Point d) (s : ℝ) : Fin 5 → ℝ :=
  ![s, physicalRegularization ε y, ⟪y, r⟫_ℝ, t, ‖r‖ ^ 2]

theorem frozenScalarCoordinates_continuous (ε : ℝ≥0) (t : ℝ) (r : Point d) :
    Continuous (fun z : Point d × ℝ => frozenScalarCoordinates ε t r z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact (contDiff_physicalRegularization ε (n := 1)).continuous.comp continuous_fst
  · exact continuous_fst.inner continuous_const
  · exact continuous_const
  · exact continuous_const

theorem retainedXLinear_frozenScalarCoordinates (ε : ℝ≥0) (t : ℝ)
    (r y : Point d) (s : ℝ) :
    retainedXLinear (frozenScalarCoordinates ε t r y s) =
      s + t + physicalRegularization ε y := by
  rw [retainedXLinear_apply]
  change s + physicalRegularization ε y + t = _
  ring

theorem retainedDenominatorLinear_frozenScalarCoordinates (ε : ℝ≥0) (t : ℝ)
    (r y : Point d) (s : ℝ) :
    retainedDenominatorLinear (frozenScalarCoordinates ε t r y s) =
      gaussianFrozenDenominator ε t r y := by
  rw [retainedDenominatorLinear_apply]
  change t + physicalRegularization ε y + 2 * ⟪y, r⟫_ℝ + ‖r‖ ^ 2 = _
  rw [gaussianFrozenDenominator, frozenDSymbol, physicalMomentum_momentumToFrequency]
  rfl

def frozenCompactScalarSymbol (ε : ℝ≥0) (t : ℝ) (r y : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    BoundedSymbol (Point d) where
  symbol ξ := (F (frozenScalarCoordinates ε t r y (shellX d 0 ξ)) : ℂ)
  measurable := (Complex.continuous_ofReal.comp
    (hF.continuous.comp
      ((frozenScalarCoordinates_continuous ε t r).comp
        (continuous_const.prodMk (continuous_shellX d 0))))).measurable
  bound := compactScalarBound F hF hc
  norm_le ξ := by
    rw [Complex.norm_real]
    exact compactScalar_norm_le_bound F hF hc _

theorem frozenCompactScalarSymbol_joint_measurable (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Measurable (fun z : Point d × Point d =>
      (frozenCompactScalarSymbol ε t r z.1 F hF hc).symbol z.2) :=
  (Complex.continuous_ofReal.comp
    (hF.continuous.comp ((frozenScalarCoordinates_continuous ε t r).comp
      (continuous_fst.prodMk ((continuous_shellX d 0).comp continuous_snd))))).measurable

theorem frozenCompactScalarSymbol_radialEndpointCutoff (ε : ℝ≥0) (t : ℝ)
    (r y : Point d) (u : CompactRadialProfile) (α θ : CompactSmoothPairProfile)
    (f g : ℝ → ℝ)
    (hF : ContDiff ℝ 1 (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g))
    (hc : HasCompactSupport (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g))
    (us : List CompactRadialProfile) (hu : u ∈ us) (ξ : Point d) :
    ((radialEndpointCutoff us).symbol 0).symbol ξ *
      (frozenCompactScalarSymbol ε t r y
        (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g) hF hc).symbol ξ =
      (frozenCompactScalarSymbol ε t r y
        (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g) hF hc).symbol ξ := by
  let v := frozenScalarCoordinates ε t r y (shellX d 0 ξ)
  change ((radialEndpointCutoff us).profile (shellX d 0 ξ) : ℂ) *
    ((envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g v : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul]
  congr 1
  change (radialEndpointCutoff us).profile (v 0) *
    envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g v = _
  unfold envelopedRetainedScalarProduct separatedScalarEnvelope retainedScalarProduct
  calc
    _ = (u.profile (v 0) * (radialEndpointCutoff us).profile (v 0)) *
      α.profile (v 1, v 2) * θ.profile (v 3, v 4) *
        (f (retainedXLinear v) * g (retainedDenominatorLinear v)) := by ring
    _ = _ := by rw [radialEndpointCutoff_profile_mul us u hu]

end HighDimensionalNeumannPolya
