module

public import HighDimensionalNeumannPolya.SourceRadialWords

/-!
Actual single-kernel compact cyclic traces and endpoint enclosure.
The source's one-kernel relative trace is zero in both channels.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem integral_positionSymbol (Ω : Opens (Point d)) :
    (∫ x, (positionSymbol Ω).symbol x) = (domainVolume (Ω : Set (Point d)) : ℂ) := by
  change (∫ x, (Ω : Set (Point d)).indicator (fun _ => (1 : ℂ)) x) = _
  rw [integral_indicator Ω.isOpen.measurableSet]
  simp only [setIntegral_const, Complex.real_smul, mul_one, measureReal_def, domainVolume]

theorem compactRadial_positionSandwich_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile)
    {v t : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t) :
    IsTraceClass ((z.symbol v).operator volume * positionProjection Ω *
      (w.symbol v).operator volume) ∧
      operatorTrace ((z.symbol v).operator volume * positionProjection Ω *
        (w.symbol v).operator volume) =
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ : Point d, (z.symbol v).symbol ξ * (w.symbol v).symbol ξ := by
  have hzc : ∀ ξ : Point d, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 →
      (z.symbol v).conjugate.symbol ξ = 0 := by
    intro ξ hξ
    change (starRingEnd ℂ) ((z.symbol v).symbol ξ) = 0
    rw [z.symbol_frozenSupported (z.physical_supported hz) ξ hξ, map_zero]
  have htrace := nonnegativeDensity_fourierSandwich_trace (positionSymbol Ω)
    (z.symbol v).conjugate (w.symbol v)
    (integrable_positionIndicator Ω hfinite) (conj_positionIndicator Ω)
    (positionIndicator_re_nonneg Ω)
    (frozenSupported_memLp 0 t _ hzc)
    (frozenSupported_memLp 0 t _ (w.symbol_frozenSupported (w.physical_supported hw)))
  have hP : fourierConjugateSymbol (positionSymbol Ω) = positionProjection Ω := by
    apply ContinuousLinearMap.ext
    intro f
    rfl
  have hzz : (z.symbol (d := d) v).conjugate.conjugate.operator volume =
      (z.symbol v).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    exact starRingEnd_self_apply _
  rw [hP, hzz] at htrace
  refine ⟨by simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using htrace.1, ?_⟩
  have hi : (∫ ξ : Point d, (starRingEnd ℂ) ((z.symbol v).conjugate.symbol ξ) *
      (w.symbol v).symbol ξ) = ∫ ξ : Point d, (z.symbol v).symbol ξ * (w.symbol v).symbol ξ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      change (starRingEnd ℂ) ((starRingEnd ℂ) ((z.symbol v).symbol ξ)) * _ = _
      rw [starRingEnd_self_apply]
  rw [hi, integral_positionSymbol] at htrace
  simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using htrace.2

theorem sourceRadialEdges_enclosed (as : List SourceRadialLetter) {v t : ℝ}
    (hs : ∀ a ∈ as, v + a.weight.radius ≤ t)
    (hC : v + (sourceRadialCutoff as).radius ≤ t) :
    ∀ s ∈ sourceRadialEdges as, s.Enclosed v t := by
  intro s hs'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs'
  exact ⟨hs a ha, hC⟩

theorem sourceRadialEdges_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (as : List SourceRadialLetter)
    (hne : as ≠ []) {v t : ℝ}
    (hs : ∀ a ∈ as, v + a.weight.radius ≤ t)
    (hC : v + (sourceRadialCutoff as).radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (supportedRadialWordOperator Ω v τ hτ (sourceRadialEdges as)) :=
  supportedRadialWord_isTraceClass Ω hfinite _ (by
    intro hnil
    exact hne (List.eq_nil_of_map_eq_nil hnil))
    (sourceRadialEdges_enclosed as hs hC) hτ

def sourceRadialSingleFreeTrace (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) : ℂ :=
  match a.kind with
  | .position => (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ : Point d, (a.weight.symbol v).symbol ξ
  | .damped => 0

theorem sourceRadialSingle_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (a : SourceRadialLetter) {v t : ℝ}
    (ha : v + a.weight.radius ≤ t)
    (hC : v + (sourceRadialCutoff [a]).radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (supportedRadialWordOperator Ω v τ hτ (sourceRadialEdges [a])) ∧
      operatorTrace (supportedRadialWordOperator Ω v τ hτ (sourceRadialEdges [a])) =
        sourceRadialSingleFreeTrace Ω v a := by
  have he : supportedRadialWordOperator Ω v τ hτ (sourceRadialEdges [a]) =
      (a.weight.symbol v).operator volume * a.kind.operator Ω τ hτ *
        ((sourceRadialCutoff [a]).symbol v).operator volume := by
    simp only [supportedRadialWordOperator, sourceRadialEdges, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      SourceRadialLetter.supported, SupportedRadialEdge.operator]
  rw [he]
  cases hk : a.kind with
  | position =>
    simp only [hk, RadialKernelKind.operator, sourceRadialSingleFreeTrace]
    have h := compactRadial_positionSandwich_trace Ω hfinite a.weight (sourceRadialCutoff [a]) ha hC
    refine ⟨h.1, h.2.trans ?_⟩
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      change (a.weight.profile (shellX d v ξ) : ℂ) *
        ((radialEndpointCutoff (sourceRadialProfiles [a])).profile (shellX d v ξ) : ℂ) =
          (a.weight.profile (shellX d v ξ) : ℂ)
      rw [← Complex.ofReal_mul, radialEndpointCutoff_profile_mul _ _ (by simp [sourceRadialProfiles])]
  | damped =>
    simp only [hk, RadialKernelKind.operator, sourceRadialSingleFreeTrace]
    exact radialDampedOperator_trace_zero Ω hfinite a.weight (sourceRadialCutoff [a]) ha hC hτ

end HighDimensionalNeumannPolya
