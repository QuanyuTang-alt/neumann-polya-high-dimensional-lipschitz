module

public import HighDimensionalNeumannPolya.FrozenFamilyContinuity
public import HighDimensionalNeumannPolya.OriginalQuantumDensityBoundary
public import Mathlib.MeasureTheory.Integral.Prod

/-!
Actual integrated quantum counts are almost everywhere strongly
measurable under any finite law of the admissible frozen parameters.
Their upper complex trace-log slices are continuous on the active
support; the actual boundary limit, rather than an assumed count
regularity statement, supplies measurability of the real count.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

abbrev FrozenTranslation (d : ℕ) (ε : ℝ≥0) :=
  {r : Point d // ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val}

abbrev OrdinaryFrozenParameters (d : ℕ) (ε : ℝ≥0) :=
  FrozenTranslation d ε × Icc (0 : ℝ) 2

theorem aestronglyMeasurable_continuousOn_parameter_integral
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [SFinite ν] {K : Set ℝ} (hK : MeasurableSet K)
    {F : X × ℝ → ℝ} (hF : ContinuousOn F (univ ×ˢ K))
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    AEStronglyMeasurable (fun x => ∫ s in K, ρ s * F (x, s)) ν := by
  have hm : AEStronglyMeasurable (fun p : X × ℝ => ρ p.2 * F p)
      ((ν.prod volume).restrict (univ ×ˢ K)) :=
    ((hρ.comp continuous_snd).continuousOn.mul hF).aestronglyMeasurable
      (MeasurableSet.univ.prod hK)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hm
  exact hm.integral_prod_right'

theorem aestronglyMeasurable_boundary_integral
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : ℝ → X → ℝ} {f : X → ℝ} {U : ℝ}
    (hU : 0 < U)
    (hm : ∀ u ∈ Ioc (0 : ℝ) U, AEStronglyMeasurable (F u) ν)
    (hlim : ∀ x, Tendsto (fun u => F u x) (𝓝[>] 0) (𝓝 (f x))) :
    AEStronglyMeasurable f ν := by
  let h : ℕ → ℝ := fun n => U * (1 / ((n : ℝ) + 1))
  have hh (n : ℕ) : h n ∈ Ioc (0 : ℝ) U := by
    refine ⟨by dsimp only [h]; positivity, ?_⟩
    dsimp only [h]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    exact (mul_le_mul_of_nonneg_left
      ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr hn) hU.le).trans_eq
        (mul_one U)
  have ht : Tendsto h atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => (hh n).1⟩
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul U
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => hm (h n) (hh n))
    (Eventually.of_forall fun x => (hlim x).comp ht)

variable {d : ℕ}

theorem ordinary_frozen_traceLog_slice_continuousOn
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t σ Λ u : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (hΛ : 0 < Λ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    {K : Set ℝ} (hsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val) :
    ContinuousOn (fun p : OrdinaryFrozenParameters d ε × ℝ =>
      (operatorTrace (TraceOperator.spectralLog
        (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          p.1.2 p.1.1 j σ b ((p.2 : ℂ) + Complex.I * u)) Λ).operator).im)
      (univ ×ˢ K) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let S : Set (OrdinaryFrozenParameters d ε × ℝ) := univ ×ˢ K
  have hA : Continuous (fun p : S => ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) p.val.1.2 p.val.1.1 j σ b
        ((p.val.2 : ℂ) + Complex.I * u)) := by
    apply continuous_ordinarySignedAnalyticFamily_data Ω hfinite ε ha
      (hδ.trans_le hδt) (by linarith : 0 < δ / 2) j σ b
        (by fun_prop) (by fun_prop) (by fun_prop)
    intro p ξ
    have h := ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt p.val.1.2.property.1
      hε hεδ p.val.1.1.val ξ p.val.1.1.property j hσ (hsub _ p.property.2) hu.le huε
    simpa only [compactOriginalOrdinary_apply] using h
  have hq := continuous_param_nuclearTraceLog hA hΛ (by
    intro p R hR
    exact (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt
      p.val.1.2.property.1 p.val.1.2.property.2 hR hε hεδ p.val.1.1.val
        p.val.1.1.property j hσ (hsub _ p.property.2) hu huε b hb hbreal hang).1)
  exact Complex.continuous_im.comp hq

theorem central_frozen_traceLog_slice_continuousOn
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ u : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (hΛ : 0 < Λ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    {K : Set ℝ} (hsub : K ⊆ Icc 0 2) :
    ContinuousOn (fun p : FrozenTranslation d ε × ℝ =>
      (operatorTrace (TraceOperator.spectralLog
        (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          p.1 b ((p.2 : ℂ) + Complex.I * u)) Λ).operator).im)
      (univ ×ˢ K) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let S : Set (FrozenTranslation d ε × ℝ) := univ ×ˢ K
  have hA : Continuous (fun p : S => centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) p.val.1 b ((p.val.2 : ℂ) + Complex.I * u)) := by
    apply continuous_centralSignedAnalyticFamily_data Ω hfinite ε ha
      (hδ.trans_le hδt) hδ b (by fun_prop) (by fun_prop)
    intro p ξ
    exact compactOriginalCentral_re_lower (originalAnalyticFrequencySet ε t) ε hδ
      hδt (hsub p.property.2).1 p.val.1.val p.val.1.property u ξ
  have hq := continuous_param_nuclearTraceLog hA hΛ (by
    intro p R hR
    exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt
      (hsub p.property.2).1 (hsub p.property.2).2 hR hε hu hu₂ p.val.1.val
        p.val.1.property b hb hbreal hang).1)
  exact Complex.continuous_im.comp hq

theorem ordinary_frozen_quantum_count_aestronglyMeasurable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t σ Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (j : Fin d) (hσ : |σ| = 1) (hΛ : 0 < Λ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    {K : Set ℝ} (hK : IsCompact K)
    (hsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (ν : Measure (OrdinaryFrozenParameters d ε)) [SFinite ν] :
    AEStronglyMeasurable (fun p => ∫ s in K, ρ s *
      (Module.finrank ℂ (positiveSpectralSubspace
        ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          p.2 p.1 j σ b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) ν := by
  have hρi : IntegrableOn ρ K := hρ.continuousOn.integrableOn_compact hK
  have hm := aestronglyMeasurable_boundary_integral
    (ν := ν) (U := (ε : ℝ) * decayWeight j.val)
    (mul_pos hεpos (decayWeight_pos _))
    (fun u hu => aestronglyMeasurable_continuousOn_parameter_integral ν hK.measurableSet
      (ordinary_frozen_traceLog_slice_continuousOn Ω hfinite ε ha hδ hδt
        hε hεδ j hσ hu.1 hu.2 hΛ b hb hbreal hang hsub) hρ)
    (fun p : OrdinaryFrozenParameters d ε =>
      ordinarySignedAnalyticFamily_density_traceLog_boundary Ω hfinite ε ha hδ hδt
        p.2.property.1 p.2.property.2 hεpos hε hεδ p.1.val p.1.property j hσ b
          hb hbreal hang hΛ hK hsub hρi)
  have he (p : OrdinaryFrozenParameters d ε) :
      (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
        ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          p.2 p.1 j σ b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) =
        Real.pi * ∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
          ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
            p.2 p.1 j σ b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by ring
  simp only [he] at hm
  simpa only [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] using
    hm.const_mul Real.pi⁻¹

theorem central_frozen_quantum_count_aestronglyMeasurable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hΛ : 0 < Λ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Icc 0 2)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (ν : Measure (FrozenTranslation d ε)) [SFinite ν] :
    AEStronglyMeasurable (fun r : FrozenTranslation d ε => ∫ s in K, ρ s *
      (Module.finrank ℂ (positiveSpectralSubspace
        ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          r b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) ν := by
  have hρi : IntegrableOn ρ K := hρ.continuousOn.integrableOn_compact hK
  have hm := aestronglyMeasurable_boundary_integral
    (ν := ν) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun u hu => aestronglyMeasurable_continuousOn_parameter_integral ν hK.measurableSet
      (central_frozen_traceLog_slice_continuousOn Ω hfinite ε hd ha hδ hδt
        hε hu.1 hu.2 hΛ b hb hbreal hang hsub) hρ)
    (fun r : FrozenTranslation d ε =>
      centralSignedAnalyticFamily_density_traceLog_boundary Ω hfinite ε hd ha hδ hδt
        hε r.val r.property b hb hbreal hang hΛ hK hsub hρi)
  have he (r : FrozenTranslation d ε) :
      (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
        ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          r b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) =
        Real.pi * ∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
          ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
            r b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by ring
  simp only [he] at hm
  simpa only [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] using
    hm.const_mul Real.pi⁻¹

end HighDimensionalNeumannPolya
