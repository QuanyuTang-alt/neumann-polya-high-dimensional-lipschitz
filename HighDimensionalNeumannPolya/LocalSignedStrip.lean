module

public import HighDimensionalNeumannPolya.UniversalStripConstants
public import HighDimensionalNeumannPolya.AffineStripLocalization

/-! Local analytic continuations of a self-adjoint matrix family. The
choice of averaging direction may depend on the prescribed signs. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {n : ℕ} {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def SignedStripOn (A : ParameterSpace (n+1) → H →L[ℂ] H) (v : ParameterSpace (n+1))
    (Q : Set (ParameterSpace (n+1))) (σ κ h : ℝ) : Prop :=
  ∀ p, ∃ L : ℂ → H →L[ℂ] H, (∀ z, AnalyticAt ℂ L z) ∧
    (∀ s : ℝ, L s = A (p + s • v)) ∧
    ∀ u ∈ Ioc (0:ℝ) h, ∀ s : ℝ, p + s • v ∈ Q → ∀ w,
      κ * u * ‖w‖ ^ 2 ≤ σ * (⟪w, L ((s:ℂ) + Complex.I * u) w⟫_ℂ).im

theorem SignedStripOn.chart {A : ParameterSpace (n+1) → H →L[ℂ] H}
    {v : ParameterSpace (n+1)} {Q : Set (ParameterSpace (n+1))} {σ κ h : ℝ}
    (hL : SignedStripOn A v Q σ κ h)
    (e : (ParameterSpace n × ℝ) ≃L[ℝ] ParameterSpace (n+1)) (hev : e (0,1) = v)
    (t : ParameterSpace n) :
    ∃ L : ℂ → H →L[ℂ] H, (∀ z, AnalyticAt ℂ L z) ∧
      (∀ s : ℝ, L s = A (e (t,s))) ∧
      ∀ u ∈ Ioc (0:ℝ) h, ∀ s : ℝ, e (t,s) ∈ Q → ∀ w,
        κ * u * ‖w‖ ^ 2 ≤ σ * (⟪w, L ((s:ℂ) + Complex.I * u) w⟫_ℂ).im := by
  have he (s : ℝ) : e (t,0) + s • v = e (t,s) := by
    rw [← hev, ← map_smul, ← map_add]
    simp
  simpa only [he] using hL (e (t,0))

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem local_signed_trace_estimate
    {ρ : ParameterSpace (n+1) → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {A : ParameterSpace (n+1) → H →L[ℂ] H} (hm : Measurable A)
    (hA : ∀ p, IsSelfAdjoint (A p)) (C : K →L[ℂ] H)
    {a σ κ h : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hκ : 0 < κ) (hh : 0 < h) (hh1 : h ≤ 1)
    {v : ParameterSpace (n+1)} (hv : ‖v‖ = 1)
    {Q : Set (ParameterSpace (n+1))} (ho : IsOpen Q) (hQ : Convex ℝ Q)
    (hs : tsupport ρ ⊆ Q) (hL : SignedStripOn A v Q σ κ h) :
    ‖∫ p, ρ p * operatorTrace (signedDampedResolvent (compressedResolvent (A p) C) a σ)‖ ≤
      (singleStripConstant * a * hilbertSchmidtNorm C ^ 2) *
        parameterDirectionalDensityCost volume ρ v κ h 1 := by
  obtain ⟨e, hev, he⟩ := unit_volume_chart v hv
  have hi := integrable_density_signedCompressedTrace volume hm hA C
    (hρ.continuous.integrable_of_hasCompactSupport hc) ha hσ
  rw [← hev]
  refine affine_strip_localization volume volume hρ hc e he ho hQ hs hκ hh
    (by have := singleStripConstant_pos; positivity) 1 hi
    (fun p hp => by simp only [hp, zero_mul]) ?_
  intro t l r hlr hl hr hmem
  obtain ⟨L, hLa, hLr, hLc⟩ := hL.chart e hev t
  have hb := singleStripEstimate H K L C a σ κ h ha hσ hκ hh hh1 _
    (density_slice_smooth e hρ t) (density_slice_compact e hc t) l r hlr hl hr
    (fun s _ => hLa _) (fun s _ => by rw [hLr]; exact hA _)
    (fun _ _ _ _ => (hLa _).differentiableAt)
    (fun u hu s hs => hLc u hu s (hmem s hs))
  simp only [finiteCompressedSignedTrace, hLr] at hb
  exact hb.trans_eq (by ring)

end HighDimensionalNeumannPolya
