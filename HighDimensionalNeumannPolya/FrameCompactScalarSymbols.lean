module

public import HighDimensionalNeumannPolya.RetainedSeparatedFrameApproximation

/-!
Actual bounded symbols of the original enveloped coefficient and its
separated polynomial approximation. The original radial cutoff acts
identically on both, in every frame and dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem contDiff_envelopedRetainedScalarProduct
    {H : (Fin 5 → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (envelopedRetainedScalarProduct H f g) :=
  hH.mul ((hf.comp retainedXLinear.contDiff).mul
    (hg.comp retainedDenominatorLinear.contDiff))

theorem hasCompactSupport_envelopedRetainedScalarProduct
    {H : (Fin 5 → ℝ) → ℝ} (hH : HasCompactSupport H) (f g : ℝ → ℝ) :
    HasCompactSupport (envelopedRetainedScalarProduct H f g) :=
  hH.mul_right

def compactScalarBound (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) : ℝ≥0 :=
  ⟨max (hF.continuous.bounded_above_of_compact_support hc).choose 0, le_max_right _ _⟩

theorem compactScalar_norm_le_bound (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (v : Fin 5 → ℝ) :
    ‖F v‖ ≤ compactScalarBound F hF hc :=
  ((hF.continuous.bounded_above_of_compact_support hc).choose_spec v).trans
    (le_max_left _ _)

variable {d : ℕ}

def frameCompactScalarSymbol (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (U : OrthogonalFrame d) : BoundedSymbol (Point d) where
  symbol ξ := (framePhysicalScalarPullback ε t r F U (physicalMomentum ξ) : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol
      (contDiff_framePhysicalScalarPullback ε t r hF U)).continuous.measurable
  bound := compactScalarBound F hF hc
  norm_le ξ := by
    rw [Complex.norm_real]
    exact compactScalar_norm_le_bound F hF hc _

theorem physicalScalarCoordinates_frame_radial (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (U : OrthogonalFrame d) (ξ : Point d) :
    physicalScalarCoordinates ε ((d : ℝ) / 2) t r
      (frameIsometry U (physicalMomentum ξ)) 0 = shellX d 0 ξ := by
  change (d : ℝ) / 2 - ‖frameIsometry U (physicalMomentum ξ)‖ ^ 2 =
    (d : ℝ) / 2 + 0 - ‖physicalMomentum ξ‖ ^ 2
  rw [(frameIsometry U).norm_map, add_zero]

theorem frameCompactScalarSymbol_radialEndpointCutoff (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (u : CompactRadialProfile) (α θ : CompactSmoothPairProfile)
    (f g : ℝ → ℝ) (hF : ContDiff ℝ 1
      (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g))
    (hc : HasCompactSupport
      (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g))
    (us : List CompactRadialProfile) (hu : u ∈ us)
    (U : OrthogonalFrame d) (ξ : Point d) :
    (frameCompactScalarSymbol ε t r
      (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g) hF hc U).symbol ξ *
        ((radialEndpointCutoff us).symbol 0).symbol ξ =
      (frameCompactScalarSymbol ε t r
        (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g) hF hc U).symbol ξ := by
  let v := physicalScalarCoordinates ε ((d : ℝ) / 2) t r
    (frameIsometry U (physicalMomentum ξ))
  have hv : v 0 = shellX d 0 ξ := physicalScalarCoordinates_frame_radial ε t r U ξ
  change ((envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g v : ℝ) : ℂ) *
    ((radialEndpointCutoff us).profile (shellX d 0 ξ) : ℂ) = _
  rw [← Complex.ofReal_mul]
  congr 1
  change envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g v *
    (radialEndpointCutoff us).profile (shellX d 0 ξ) =
      envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) f g v
  unfold envelopedRetainedScalarProduct separatedScalarEnvelope retainedScalarProduct
  rw [← hv]
  calc
    (u.profile (v 0) * α.profile (v 1, v 2) * θ.profile (v 3, v 4) *
      (f (retainedXLinear v) * g (retainedDenominatorLinear v))) *
        (radialEndpointCutoff us).profile (v 0) =
      (u.profile (v 0) * (radialEndpointCutoff us).profile (v 0)) *
        α.profile (v 1, v 2) * θ.profile (v 3, v 4) *
          (f (retainedXLinear v) * g (retainedDenominatorLinear v)) := by ring
    _ = _ := by rw [radialEndpointCutoff_profile_mul us u hu]

def retainedOriginalFrameSymbol (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (t R : ℝ) (r : Point d)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (U : OrthogonalFrame d) : BoundedSymbol (Point d) :=
  frameCompactScalarSymbol ε t r
    (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
      (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j))
    ((contDiff_envelopedRetainedScalarProduct (contDiff_separatedScalarEnvelope u α θ)
      (contDiff_retainedNumeratorProfile ha R z)
      (contDiff_inversePowerExtension hδ z.powers.j)).of_le (by norm_num))
    (hasCompactSupport_envelopedRetainedScalarProduct
      (hasCompactSupport_separatedScalarEnvelope u α θ) _ _) U

def retainedSeparatedFrameSymbol (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (q w : ℝ[X]) (u : CompactRadialProfile) (α θ : CompactSmoothPairProfile)
    (U : OrthogonalFrame d) : BoundedSymbol (Point d) :=
  frameCompactScalarSymbol ε t r
    (envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ) q.eval w.eval)
    ((contDiff_envelopedRetainedScalarProduct (contDiff_separatedScalarEnvelope u α θ)
      (q.contDiff_aeval ∞) (w.contDiff_aeval ∞)).of_le (by norm_num))
    (hasCompactSupport_envelopedRetainedScalarProduct
      (hasCompactSupport_separatedScalarEnvelope u α θ) _ _) U

theorem retainedOriginalFrameSymbol_eq_physical (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) {t : ℝ} (hδt : δ ≤ t) (R : ℝ) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (U : OrthogonalFrame d) (ξ : Point d) :
    (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U).symbol ξ =
      ((separatedScalarEnvelope u α θ
          (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
            (frameIsometry U (physicalMomentum ξ))) *
        physicalFixedRetainedProduct ε a t 0 r R z
          (frameIsometry U (physicalMomentum ξ)) : ℝ) : ℂ) := by
  have h := physicalScalarPullback_retainedSeparatedError (a := a)
    ([] : List SeparatedScalarProfile) ε hδ hδt R r hr z u α θ
    (frameIsometry U (physicalMomentum ξ))
  simp only [physicalScalarPullback, retainedSeparatedError, separatedScalarSum,
    List.map_nil, List.sum_nil, zero_sub, neg_inj] at h
  exact congrArg Complex.ofReal h

theorem retainedSeparatedFrameSymbol_eq_sum (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (q w : ℝ[X]) (u : CompactRadialProfile) (α θ : CompactSmoothPairProfile)
    (U : OrthogonalFrame d) (ξ : Point d) :
    (retainedSeparatedFrameSymbol ε t r q w u α θ U).symbol ξ =
      (separatedScalarSum
        (separatedPolynomialProfiles (retainedSeparatedPolynomial q w) u α θ)
        (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
          (frameIsometry U (physicalMomentum ξ))) : ℂ) := by
  rw [separatedScalarSum_polynomial]
  rfl

end HighDimensionalNeumannPolya
