module

public import HighDimensionalNeumannPolya.FrozenScalarSourceTrace
public import HighDimensionalNeumannPolya.RetainedFrameWord
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
The original retained coefficient with its angular coordinates frozen.
The true reciprocal denominator agrees with its smooth extension on the
admissible range. A single pair of scalar polynomials precedes all
physical and frozen instances, with a genuine radial derivative bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal InnerProductSpace ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenRetainedProduct (ε : ℝ≥0) (a t R : ℝ) (r y : Point d)
    (z : FixedProductRetainedPowers) (s : ℝ) : ℝ :=
  retainedNumeratorProfile a R z (s + t + physicalRegularization ε y) *
    inversePowerProfile z.powers.j (gaussianFrozenDenominator ε t r y)

theorem frozenRetainedProduct_eq_scalar (ε : ℝ≥0) (a t R : ℝ)
    (r y : Point d) (z : FixedProductRetainedPowers) (s : ℝ) :
    frozenRetainedProduct ε a t R r y z s =
      retainedScalarProduct (retainedNumeratorProfile a R z)
        (inversePowerProfile z.powers.j) (frozenScalarCoordinates ε t r y s) := by
  rw [retainedScalarProduct, retainedXLinear_frozenScalarCoordinates,
    retainedDenominatorLinear_frozenScalarCoordinates]
  rfl

def frozenRetainedOriginalSymbol (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (t R : ℝ) (r y : Point d)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) : BoundedSymbol (Point d) :=
  frozenCompactScalarSymbol ε t r y
    (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
      (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j))
    ((contDiff_envelopedRetainedScalarProduct (contDiff_separatedScalarEnvelope u α θ)
      (contDiff_retainedNumeratorProfile ha R z)
      (contDiff_inversePowerExtension hδ z.powers.j)).of_le (by norm_num))
    (hasCompactSupport_envelopedRetainedScalarProduct
      (hasCompactSupport_separatedScalarEnvelope u α θ) _ _)

def frozenRetainedApproximationSymbol (ε : ℝ≥0) (t : ℝ) (r y : Point d)
    (q w : ℝ[X]) (u : CompactRadialProfile) (α θ : CompactSmoothPairProfile) :
    BoundedSymbol (Point d) :=
  frozenCompactScalarSymbol ε t r y
    (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval)
    ((contDiff_envelopedRetainedScalarProduct (contDiff_separatedScalarEnvelope u α θ)
      (q.contDiff_aeval ∞) (w.contDiff_aeval ∞)).of_le (by norm_num))
    (hasCompactSupport_envelopedRetainedScalarProduct
      (hasCompactSupport_separatedScalarEnvelope u α θ) _ _)

theorem frozenRetainedOriginalSymbol_value (ε : ℝ≥0) {a δ t : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (R : ℝ) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (ξ : Point d) :
    (frozenRetainedOriginalSymbol ε ha hδ t R r y z u α θ).symbol ξ =
      ((separatedScalarEnvelope u α θ (frozenScalarCoordinates ε t r y (shellX d 0 ξ)) *
        frozenRetainedProduct ε a t R r y z (shellX d 0 ξ) : ℝ) : ℂ) := by
  rw [frozenRetainedProduct_eq_scalar]
  change ((separatedScalarEnvelope u α θ (frozenScalarCoordinates ε t r y (shellX d 0 ξ)) *
    (retainedNumeratorProfile a R z
      (retainedXLinear (frozenScalarCoordinates ε t r y (shellX d 0 ξ))) *
      inversePowerExtension δ z.powers.j
        (retainedDenominatorLinear (frozenScalarCoordinates ε t r y (shellX d 0 ξ)))) : ℝ) : ℂ) = _
  rw [retainedDenominatorLinear_frozenScalarCoordinates,
    inversePowerExtension_eq hδ (gaussianFrozenDenominator_ge ε hδt r hr y)]
  rw [retainedScalarProduct, retainedDenominatorLinear_frozenScalarCoordinates]

theorem frozenScalarCoordinates_hasDerivAt (ε : ℝ≥0) (t : ℝ)
    (r y : Point d) (s : ℝ) :
    HasDerivAt (frozenScalarCoordinates ε t r y) (![1, 0, 0, 0, 0] : Fin 5 → ℝ) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id s
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _

theorem frozenScalarApproximation_deriv_le (ε : ℝ≥0) (t : ℝ)
    (r y : Point d) (s : ℝ) {F : (Fin 5 → ℝ) → ℝ}
    (hF : DifferentiableAt ℝ F (frozenScalarCoordinates ε t r y s))
    {η : ℝ} (hη : 0 ≤ η) (hbound : ‖fderiv ℝ F (frozenScalarCoordinates ε t r y s)‖ ≤ η) :
    |deriv (fun v => F (frozenScalarCoordinates ε t r y v)) s| ≤ η := by
  have h := hF.hasFDerivAt.comp_hasDerivAt s (frozenScalarCoordinates_hasDerivAt ε t r y s)
  change HasDerivAt (fun v => F (frozenScalarCoordinates ε t r y v)) _ s at h
  rw [h.deriv]
  have hv : ‖(![1, 0, 0, 0, 0] : Fin 5 → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> norm_num
  have hn := ContinuousLinearMap.le_opNorm (fderiv ℝ F (frozenScalarCoordinates ε t r y s))
    (![1, 0, 0, 0, 0] : Fin 5 → ℝ)
  rw [Real.norm_eq_abs] at hn
  exact hn.trans ((mul_le_mul hbound hv (norm_nonneg _) hη).trans_eq (mul_one _))

theorem exists_commonRetainedCoefficient_polynomials {a δ η : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hη : 0 < η) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ∃ q w : ℝ[X],
      (∀ v : Fin 5 → ℝ,
        |envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval v -
          envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
            (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v| ≤ η ∧
        ‖fderiv ℝ (fun v => envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
          q.eval w.eval v - envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
            (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v) v‖ ≤ η) ∧
      ∀ d : ℕ, ∀ ε : ℝ≥0, ∀ t : ℝ, ∀ r y : Point d, ∀ s : ℝ,
        let F : (Fin 5 → ℝ) → ℝ := fun v =>
          envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval v -
          envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
            (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v
        |F (frozenScalarCoordinates ε t r y s)| ≤ η ∧
          |deriv (fun v => F (frozenScalarCoordinates ε t r y v)) s| ≤ η := by
  obtain ⟨q, w, hqw⟩ := exists_envelopedRetainedScalarProduct_C1_approximation
    (contDiff_separatedScalarEnvelope u α θ) (hasCompactSupport_separatedScalarEnvelope u α θ)
    (contDiff_retainedNumeratorProfile ha R z) (contDiff_inversePowerExtension hδ _) hη
  refine ⟨q, w, hqw, ?_⟩
  intro d ε t r y s
  let F : (Fin 5 → ℝ) → ℝ := fun v =>
    envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval v -
    envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
      (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_envelopedRetainedScalarProduct (contDiff_separatedScalarEnvelope u α θ)
      (q.contDiff_aeval ∞) (w.contDiff_aeval ∞)).sub
      (contDiff_envelopedRetainedScalarProduct (contDiff_separatedScalarEnvelope u α θ)
        (contDiff_retainedNumeratorProfile ha R z) (contDiff_inversePowerExtension hδ _))
  exact ⟨(hqw _).1, frozenScalarApproximation_deriv_le ε t r y s
    (hF.differentiable (by norm_num) _) hη.le (hqw _).2⟩

def RetainedFrameCoefficient.frozenOriginalSymbol (s : RetainedFrameCoefficient)
    (ε : ℝ≥0) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r y : Point d) :
    BoundedSymbol (Point d) :=
  frozenRetainedOriginalSymbol ε ha hδ t s.radiusParameter r y s.powers
    s.radial s.angular s.parameter

def RetainedFrameCoefficient.frozenApproximationSymbol (s : RetainedFrameCoefficient)
    (ε : ℝ≥0) (t : ℝ) (r y : Point d) (q w : ℝ[X]) : BoundedSymbol (Point d) :=
  frozenRetainedApproximationSymbol ε t r y q w s.radial s.angular s.parameter

theorem frozenRetainedWord_error_aestronglyMeasurable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) :
    AEStronglyMeasurable (fun y =>
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
        RetainedFrameCoefficient.kind -
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind)
      (relativeGaussian d) := by
  let us := xs.map RetainedFrameCoefficient.radial
  have hs (s) (hsm : s ∈ xs) : s.radial ∈ us := List.mem_map.mpr ⟨s, hsm, rfl⟩
  have ho := scalarSourceRelativeTrace_parameter_aestronglyMeasurable Ω hfinite 0 τ hτ
    (radialEndpointCutoff us) xs hn
    (fun y s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind
    (fun _ _ => frozenCompactScalarSymbol_joint_measurable ε t r _ _ _)
    (fun y s hsm ξ =>
      frozenCompactScalarSymbol_radialEndpointCutoff ε t r y s.radial s.angular s.parameter
        _ _ _ _ us (hs s hsm) ξ) (relativeGaussian d)
  have ha := scalarSourceRelativeTrace_parameter_aestronglyMeasurable Ω hfinite 0 τ hτ
    (radialEndpointCutoff us) xs hn
    (fun y s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
    RetainedFrameCoefficient.kind
    (fun _ _ => frozenCompactScalarSymbol_joint_measurable ε t r _ _ _)
    (fun y s hsm ξ =>
      frozenCompactScalarSymbol_radialEndpointCutoff ε t r y s.radial s.angular s.parameter
        _ _ _ _ us (hs s hsm) ξ) (relativeGaussian d)
  exact ha.sub ho

end HighDimensionalNeumannPolya
