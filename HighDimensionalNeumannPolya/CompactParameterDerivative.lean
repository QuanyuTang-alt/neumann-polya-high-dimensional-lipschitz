module

public import HighDimensionalNeumannPolya.CompactScalarTraceLog
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Differentiation of scalar parameter integrals with fixed compact support.
Joint continuity of the explicit derivative supplies the domination required
by the integral theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem compactParameter_slit_neighborhood
    {F : ℂ × Point d → ℂ} {u₀ : Set ℂ} {z : ℂ} {K : Set (Point d)}
    (hu₀ : IsOpen u₀) (hz : z ∈ u₀) (hK : IsCompact K)
    (hF : ContinuousOn F (u₀ ×ˢ (univ : Set (Point d))))
    (hslit : ∀ ξ ∈ K, F (z, ξ) ∈ Complex.slitPlane) :
    ∃ u : Set ℂ, IsOpen u ∧ z ∈ u ∧ u ⊆ u₀ ∧
      ∀ w ∈ u, ∀ ξ ∈ K, F (w, ξ) ∈ Complex.slitPlane := by
  let n := (u₀ ×ˢ (univ : Set (Point d))) ∩ F ⁻¹' Complex.slitPlane
  have hn : IsOpen n :=
    hF.isOpen_inter_preimage (hu₀.prod isOpen_univ) Complex.isOpen_slitPlane
  have hp : ({z} : Set ℂ) ×ˢ K ⊆ n := by
    rintro ⟨w, ξ⟩ ⟨hw, hξ⟩
    rw [mem_singleton_iff] at hw
    change w = z at hw
    subst w
    exact ⟨⟨hz, mem_univ ξ⟩, hslit ξ hξ⟩
  obtain ⟨u, v, hu, _, hzu, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hn hp
  refine ⟨u ∩ u₀, hu.inter hu₀, ⟨hzu (mem_singleton z), hz⟩,
    inter_subset_right, ?_⟩
  intro w hw ξ hξ
  exact (huv (show (w, ξ) ∈ u ×ˢ v from ⟨hw.1, hKv hξ⟩)).2

theorem compactParameter_hasDerivAt_integral
    {F D : ℂ × Point d → ℂ} {u : Set ℂ} {z : ℂ} {K : Set (Point d)}
    (hu : u ∈ 𝓝 z) (hK : IsCompact K)
    (hF : ContinuousOn F (u ×ˢ K)) (hD : ContinuousOn D (u ×ˢ K))
    (hdiff : ∀ w ∈ u, ∀ ξ ∈ K, HasDerivAt (fun v => F (v, ξ)) (D (w, ξ)) w)
    (hsuppF : ∀ w ξ, ξ ∉ K → F (w, ξ) = 0)
    (hsuppD : ∀ ξ, ξ ∉ K → D (z, ξ) = 0) :
    HasDerivAt (fun w : ℂ => ∫ ξ, F (w, ξ)) (∫ ξ, D (z, ξ)) z := by
  have hfd : ContinuousOn (fun p : ℂ × Point d =>
      fderiv ℂ (fun w => F (w, p.2)) p.1) (u ×ˢ K) := by
    have hc : ContinuousOn (fun p : ℂ × Point d =>
        (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)) (D p))
        (u ×ˢ K) :=
      (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous.comp_continuousOn hD
    apply hc.congr
    intro p hp
    exact (hdiff p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hI := hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (F := fun w ξ => F (w, ξ)) hu hK hK.measurableSet
    hK.measure_lt_top.ne (Subset.refl K) hF
    (fun ξ hξ w hw => (hdiff w hw ξ hξ).differentiableAt.differentiableWithinAt) hfd
  have hint : Integrable
      (fun ξ => fderiv ℂ (fun w => F (w, ξ)) z) (volume.restrict K) :=
    (hfd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hξ => ⟨mem_of_mem_nhds hu, hξ⟩)).integrableOn_compact hK
  have he : (∫ ξ in K, fderiv ℂ (fun w => F (w, ξ)) z) (1 : ℂ) =
      ∫ ξ in K, D (z, ξ) := by
    rw [ContinuousLinearMap.integral_apply hint]
    apply setIntegral_congr_fun hK.measurableSet
    intro ξ hξ
    change (fderiv ℂ (fun w => F (w, ξ)) z) 1 = D (z, ξ)
    rw [(hdiff z (mem_of_mem_nhds hu) ξ hξ).hasFDerivAt.fderiv]
    simp
  have h := hI.hasDerivAt
  rw [he] at h
  have eF (w : ℂ) : (∫ ξ in K, F (w, ξ)) = ∫ ξ, F (w, ξ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hsuppF w)
  have eD : (∫ ξ in K, D (z, ξ)) = ∫ ξ, D (z, ξ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hsuppD
  simpa only [eF, eD] using h

theorem compactParameter_hasDerivAt_principalLog_integral
    {ν D : ℂ × Point d → ℂ} {u : Set ℂ} {z : ℂ} {K : Set (Point d)}
    (hu : u ∈ 𝓝 z) (hK : IsCompact K)
    (hν : ContinuousOn ν (u ×ˢ K)) (hD : ContinuousOn D (u ×ˢ K))
    (hdiff : ∀ w ∈ u, ∀ ξ ∈ K, HasDerivAt (fun v => ν (v, ξ)) (D (w, ξ)) w)
    (hslit : ∀ w ∈ u, ∀ ξ ∈ K, 1 - ν (w, ξ) ∈ Complex.slitPlane)
    (hsupp : ∀ w ξ, ξ ∉ K → ν (w, ξ) = 0)
    (hsuppD : ∀ ξ, ξ ∉ K → D (z, ξ) = 0) :
    HasDerivAt (fun w : ℂ => ∫ ξ, Complex.log (1 - ν (w, ξ)))
      (∫ ξ, -D (z, ξ) / (1 - ν (z, ξ))) z := by
  have hc : ContinuousOn (fun p => 1 - ν p) (u ×ˢ K) :=
    continuousOn_const.sub hν
  apply compactParameter_hasDerivAt_integral hu hK
    (hc.clog (fun p hp => hslit p.1 hp.1 p.2 hp.2))
    (hD.neg.div hc (fun p hp =>
      Complex.slitPlane_ne_zero (hslit p.1 hp.1 p.2 hp.2)))
  · intro w hw ξ hξ
    simpa only [Pi.sub_apply, Pi.neg_apply, Pi.div_apply, zero_sub] using
      ((hasDerivAt_const w (1 : ℂ)).sub (hdiff w hw ξ hξ)).clog
        (hslit w hw ξ hξ)
  · intro w ξ hξ
    simp only [hsupp w ξ hξ, sub_zero, Complex.log_one]
  · intro ξ hξ
    change -D (z, ξ) / (1 - ν (z, ξ)) = 0
    simp only [hsuppD ξ hξ, neg_zero, zero_div]

end HighDimensionalNeumannPolya
