module

public import HighDimensionalNeumannPolya.OriginalSignedAnalyticFamily
public import HighDimensionalNeumannPolya.NuclearTraceLogMeasurability

/-!
Continuity in the frozen translation and scalar parameters, with the
original compact frequency set fixed. Continuity is in supremum norm for
the denominator, operator norm for its localized inverse root, and
nuclear norm for the original signed family.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology BoundedContinuousFunction NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

theorem continuous_compactFrozenY (S : Set (Point d)) [CompactSpace S]
    (ε : ℝ≥0) (t : ℝ) :
    Continuous (compactFrozenY S ε t : Point d → S →ᵇ ℂ) := by
  let F : Point d → C(S, ℂ) := fun r =>
    ⟨fun ξ => (frozenDSymbol ε t r ξ : ℂ),
      Complex.continuous_ofReal.comp
        ((frozenDSymbol_continuous ε t r).comp continuous_subtype_val)⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Point d × S => (frozenDSymbol ε t p.1 p.2 : ℂ))
    apply Complex.continuous_ofReal.comp
    unfold frozenDSymbol
    have hmomentum : Continuous (fun p : Point d × S => physicalMomentum (p.2 : Point d)) :=
      (show Continuous (physicalMomentum (d := d)) from by
        unfold physicalMomentum; fun_prop).comp
          (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.add
      ((regularization_continuous ε).comp (continuous_subtype_val.comp continuous_snd))).add
        (continuous_const.mul (hmomentum.inner continuous_fst))).add
          (continuous_fst.norm.pow 2)
  exact (ContinuousMap.isometryEquivBoundedOfCompact S ℂ).continuous.comp hF

theorem continuous_compactActiveMomentum (S : Set (Point d)) [CompactSpace S]
    (j : Fin d) (σ : ℝ) :
    Continuous (fun r : Point d => compactActiveMomentum S r j σ) := by
  let F : Point d → C(S, ℂ) := fun r =>
    ⟨fun ξ => (σ * (physicalMomentum (ξ : Point d) j + r j) : ℝ),
      by unfold physicalMomentum; fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Point d × S =>
      ((σ * (physicalMomentum (p.2 : Point d) j + p.1 j) : ℝ) : ℂ))
    unfold physicalMomentum
    fun_prop
  exact (ContinuousMap.isometryEquivBoundedOfCompact S ℂ).continuous.comp hF

theorem continuous_compactOriginalOrdinary_data (S : Set (Point d)) [CompactSpace S]
    (ε : ℝ≥0) (t : ℝ) (j : Fin d) (σ : ℝ)
    {r : X → Point d} {l : X → ℝ} {z : X → ℂ}
    (hr : Continuous r) (hl : Continuous l) (hz : Continuous z) :
    Continuous (fun x => compactOriginalOrdinary S ε t (l x) (r x) j σ (z x)) := by
  have hY := (continuous_compactFrozenY S ε t).comp hr
  have hv := (continuous_compactActiveMomentum S j σ).comp hr
  unfold compactOriginalOrdinary compactOrdinaryPolynomial
  exact ((hY.add ((continuous_const.mul hz).smul hv)).add
    ((hz.pow 2).smul continuous_const)).pow 2 |>.add
      ((Complex.continuous_ofReal.comp hl).smul continuous_const)

theorem continuous_compactOriginalCentral_data (S : Set (Point d)) [CompactSpace S]
    (ε : ℝ≥0) (t : ℝ) {r : X → Point d} {z : X → ℂ}
    (hr : Continuous r) (hz : Continuous z) :
    Continuous (fun x => compactOriginalCentral S ε t (r x) (z x)) := by
  exact ((continuous_compactFrozenY S ε t).comp hr).pow 2 |>.add
    (hz.smul continuous_const)

theorem continuous_uniformInversePrincipalRoot_data
    {S : Type*} [TopologicalSpace S] {f : X → S →ᵇ ℂ} {δ : ℝ}
    (hf : Continuous f) (hδ : 0 < δ)
    (hreal : ∀ x ξ, δ ^ 2 ≤ (f x ξ).re) :
    Continuous (fun x => uniformInversePrincipalRoot (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hroot : ContinuousAt uniformInversePrincipalRoot (f x) :=
    (differentiableAt_inverse (𝕜 := ℂ)
      (uniformPrincipalRoot_inverse (f x) hδ (hreal x)).1).continuousAt.comp
        (continuousAt_uniformPrincipalRoot (f x) hδ (hreal x))
  exact hroot.comp hf.continuousAt

theorem continuous_ordinarySignedAnalyticFamily_data
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t η : ℝ} (ha : 0 < a) (ht : 0 < t) (hη : 0 < η)
    (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d))
    {r : X → Point d} {l : X → ℝ} {z : X → ℂ}
    (hr : Continuous r) (hl : Continuous l) (hz : Continuous z)
    (hreal : ∀ x ξ, η ^ 2 ≤
      (compactOriginalOrdinary (originalAnalyticFrequencySet ε t)
        ε t (l x) (r x) j σ (z x) ξ).re) :
    Continuous (fun x => ordinarySignedAnalyticFamily Ω hfinite ε ha ht
      (l x) (r x) j σ b (z x)) := by
  have hden := continuous_compactOriginalOrdinary_data
    (originalAnalyticFrequencySet ε t) ε t j σ hr hl hz
  have hroot := continuous_uniformInversePrincipalRoot_data hden hη hreal
  have hloc := (localizedCompactMultiplier volume (originalAnalyticFrequencySet ε t)
    (measurableSet_originalAnalyticFrequencySet ε t) b).continuous.comp hroot
  exact TraceOperator.continuous_compRight hloc
    (TraceOperator.continuous_compLeft hloc continuous_const)

theorem continuous_centralSignedAnalyticFamily_data
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t η : ℝ} (ha : 0 < a) (ht : 0 < t) (hη : 0 < η)
    (b : BoundedSymbol (Point d)) {r : X → Point d} {z : X → ℂ}
    (hr : Continuous r) (hz : Continuous z)
    (hreal : ∀ x ξ, η ^ 2 ≤
      (compactOriginalCentral (originalAnalyticFrequencySet ε t)
        ε t (r x) (z x) ξ).re) :
    Continuous (fun x => centralSignedAnalyticFamily Ω hfinite ε ha ht
      (r x) b (z x)) := by
  have hden := continuous_compactOriginalCentral_data
    (originalAnalyticFrequencySet ε t) ε t hr hz
  have hroot := continuous_uniformInversePrincipalRoot_data hden hη hreal
  have hloc := (localizedCompactMultiplier volume (originalAnalyticFrequencySet ε t)
    (measurableSet_originalAnalyticFrequencySet ε t) b).continuous.comp hroot
  exact TraceOperator.continuous_compRight hloc
    (TraceOperator.continuous_compLeft hloc continuous_const)

theorem continuous_param_nuclearTraceLog
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : X → TraceOperator H H} {Λ : ℝ}
    (hA : Continuous A) (hΛ : 0 < Λ)
    (hu : ∀ x, ∀ R : ℝ, 0 < R → IsUnit (1 - (R⁻¹ : ℂ) • (A x).operator)) :
    Continuous (fun x => operatorTrace (TraceOperator.spectralLog (A x) Λ).operator) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : ∀ q ∈ Icc (0 : ℝ) 1, IsUnit (1 - (q : ℂ) •
      ((Λ⁻¹ : ℂ) • (A x).operator)) := by
    intro q hq
    simpa only [Complex.ofReal_inv] using resolvent_segment_isUnit_of_positive_resolvents _
      (positive_resolvents_real_smul (A x).operator (hu x) (inv_pos.mpr hΛ)) hq.1
  exact (TraceOperator.trace (H := H)).continuous.continuousAt.comp
    ((TraceOperator.differentiableAt_spectralLog (A x) Λ hs).continuousAt.comp hA.continuousAt)

end HighDimensionalNeumannPolya
