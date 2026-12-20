module

public import HighDimensionalNeumannPolya.LocalSignedStrip

/-! Two signed inverses may be continued in the same direction on a
local parameter cell. The right-hand side uses the linked HS mass. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {n : ℕ} {H K G J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
  [FiniteDimensional ℂ G] [FiniteDimensional ℂ J]

theorem local_pair_trace_estimate
    {ρ : ParameterSpace (n+1) → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {A : ParameterSpace (n+1) → H →L[ℂ] H} (hm : Measurable A)
    (hA : ∀ p, IsSelfAdjoint (A p)) (C : K →L[ℂ] H)
    {B : ParameterSpace (n+1) → G →L[ℂ] G} (hn : Measurable B)
    (hB : ∀ p, IsSelfAdjoint (B p)) (D : J →L[ℂ] G) (U : J →L[ℂ] K)
    {a σ τ κ h : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hκ : 0 < κ) (hh : 0 < h) (hh1 : h ≤ 1)
    {v : ParameterSpace (n+1)} (hv : ‖v‖ = 1)
    {Q : Set (ParameterSpace (n+1))} (ho : IsOpen Q) (hQ : Convex ℝ Q)
    (hs : tsupport ρ ⊆ Q) (hL : SignedStripOn A v Q σ κ h) (hR : SignedStripOn B v Q τ κ h) :
    ‖∫ p, ρ p * signedCompressedPairTrace (compressedResolvent (A p) C)
        (compressedResolvent (B p) D) U a σ τ‖ ≤
      (pairStripConstant * a ^ 2 * hilbertSchmidtNorm (columnInteraction C U D) ^ 2) *
        parameterDirectionalDensityCost volume ρ v κ h 2 := by
  obtain ⟨e, hev, he⟩ := unit_volume_chart v hv
  have hi := integrable_density_signedCompressedPairTrace volume hm hn hA hB C D U
    (hρ.continuous.integrable_of_hasCompactSupport hc) ha hσ hτ
  rw [← hev]
  refine affine_strip_localization volume volume hρ hc e he ho hQ hs hκ hh
    (by have := pairStripConstant_pos; positivity) 2 hi
    (fun p hp => by simp only [hp, zero_mul]) ?_
  intro t l r hlr hl hr hmem
  obtain ⟨L, hLa, hLr, hLc⟩ := hL.chart e hev t
  obtain ⟨R, hRa, hRr, hRc⟩ := hR.chart e hev t
  have hb := pairStripEstimate H G K J L R C D U a σ τ κ h ha hσ hτ hκ hh hh1 _
    (density_slice_smooth e hρ t) (density_slice_compact e hc t) l r hlr hl hr
    (fun _ _ => hLa _) (fun _ _ => hRa _)
    (fun s _ => by rw [hLr]; exact hA _) (fun s _ => by rw [hRr]; exact hB _)
    (fun _ _ _ _ => (hLa _).differentiableAt) (fun _ _ _ _ => (hRa _).differentiableAt)
    (fun u hu s hs => hLc u hu s (hmem s hs))
    (fun u hu s hs => hRc u hu s (hmem s hs))
  simp only [finiteCompressedSignedPairTrace, hLr, hRr] at hb
  exact hb.trans_eq (by ring)

end HighDimensionalNeumannPolya
