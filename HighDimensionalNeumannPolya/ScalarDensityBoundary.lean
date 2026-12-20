module

public import HighDimensionalNeumannPolya.ScalarTraceBoundary
public import HighDimensionalNeumannPolya.LogarithmicBoundaryIntegration

/-!
The actual scalar logarithmic frequency integral is measurable in the
active parameter. Its imaginary part is uniformly bounded by pi times
the volume of the compact frequency support. Both original scalar
families therefore have their boundary limit under every integrable
real density on a compact admissible parameter support.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem abs_im_scalarLog_integral_le {ν : Point d → ℂ} {F : Set (Point d)}
    (hF : IsCompact F) (hsupp : ∀ ξ, ξ ∉ F → ν ξ = 0) (Λ : ℝ) :
    |(∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν ξ)).im| ≤ volume.real F * Real.pi := by
  by_cases hi : Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) * ν ξ))
  · have he : (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν ξ)).im =
        ∫ ξ, (Complex.log (1 - (Λ⁻¹ : ℂ) * ν ξ)).im := (integral_im hi).symm
    rw [he, ← Real.norm_eq_abs]
    have hb : Integrable (F.indicator (fun _ : Point d => Real.pi)) :=
      (integrable_indicator_iff hF.measurableSet).mpr
        (integrableOn_const hF.measure_lt_top.ne)
    calc
      _ ≤ ∫ ξ, F.indicator (fun _ : Point d => Real.pi) ξ :=
        norm_integral_le_of_norm_le hb (Eventually.of_forall fun ξ => by
          by_cases hξ : ξ ∈ F
          · rw [indicator_of_mem hξ, Real.norm_eq_abs]
            exact abs_principalLog_im_le_pi _
          · simp [hsupp ξ hξ, indicator_of_notMem hξ])
      _ = _ := by rw [integral_indicator_const _ hF.measurableSet, smul_eq_mul]
  · rw [integral_undef hi]
    simp only [Complex.zero_im, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg Real.pi_pos.le

theorem measurable_scalarLog_integral {ν : ℂ × Point d → ℂ}
    (hν : Measurable ν) (Λ : ℝ) :
    Measurable (fun z : ℂ => ∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν (z, ξ))) :=
  (Complex.measurable_log.comp
    (measurable_const.sub (measurable_const.mul hν))).stronglyMeasurable
      |>.integral_prod_right' |>.measurable

theorem tendsto_scalarLog_density_integral
    {ν : ℂ × Point d → ℂ} {F : Set (Point d)} {K : Set ℝ}
    {Λ : ℝ} {ρ f : ℝ → ℝ}
    (hν : Measurable ν) (hF : IsCompact F)
    (hsupp : ∀ z ξ, ξ ∉ F → ν (z, ξ) = 0)
    (hρ : IntegrableOn ρ K)
    (hlim : ∀ᵐ s : ℝ ∂volume.restrict K, Tendsto
      (fun u : ℝ => (∫ ξ, Complex.log
        (1 - (Λ⁻¹ : ℂ) * ν ((s : ℂ) + Complex.I * u, ξ))).im)
      (𝓝[>] 0) (𝓝 (f s))) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s * (∫ ξ, Complex.log
      (1 - (Λ⁻¹ : ℂ) * ν ((s : ℂ) + Complex.I * u, ξ))).im)
      (𝓝[>] 0) (𝓝 (∫ s in K, ρ s * f s)) := by
  apply tendsto_density_integral_of_uniform_bound
    (M := volume.real F * Real.pi) hρ _ _ hlim
  · exact Eventually.of_forall fun u =>
      ((Complex.continuous_im.measurable.comp
        (measurable_scalarLog_integral hν Λ)).comp
          (show Measurable (fun s : ℝ => (s : ℂ) + Complex.I * u) from by
            fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun u => Eventually.of_forall fun s =>
      abs_im_scalarLog_integral_le hF (hsupp _) Λ

theorem ordinarySignedScalarAnalyticFamily_joint_measurable (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    {b : Point d → ℝ} (hb : Continuous b) :
    Measurable (fun p : ℂ × Point d =>
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b p.1 p.2) :=
  ((continuous_signedScalarAnalyticNumerator ε ha t hb).comp continuous_snd).measurable.div
    (continuous_ordinaryFrozenDenominator_joint ε t l r j σ).measurable

theorem centralSignedScalarAnalyticFamily_joint_measurable (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (r : Point d)
    {b : Point d → ℝ} (hb : Continuous b) :
    Measurable (fun p : ℂ × Point d =>
      centralSignedScalarAnalyticFamily ε a t r b p.1 p.2) :=
  ((continuous_signedScalarAnalyticNumerator ε ha t hb).comp continuous_snd).measurable.div
    (continuous_centralFrozenDenominator_joint ε t r).measurable

theorem ordinarySignedScalarAnalyticFamily_density_traceLog_boundary (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s * (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b
        ((s : ℂ) + Complex.I * u) ξ)).im) (𝓝[>] 0)
      (𝓝 (∫ s in K, ρ s * (Real.pi * ∫ ξ,
        scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ))) := by
  apply tendsto_scalarLog_density_integral
    (ordinarySignedScalarAnalyticFamily_joint_measurable ε ha t l r j σ hb)
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
  · intro z ξ hξ
    unfold ordinarySignedScalarAnalyticFamily signedScalarAnalyticFamily
    rw [signedScalarAnalyticNumerator_compact_support ε a t hsource ξ hξ, zero_div]
  · exact hρ
  · have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K :=
      self_mem_ae_restrict hK.isClosed.measurableSet
    filter_upwards [hmem, ae_restrict_of_ae
      (ordinarySignedScalarAnalyticFamily_ae_traceLog_boundary ε ha hδ hδt hl hΛ
        hε hεδ r hr j hσ hb hsource hang)] with s hs hbnd
    exact hbnd (hKsub s hs)

theorem centralSignedScalarAnalyticFamily_density_traceLog_boundary (ε : ℝ≥0)
    (hd : 0 < d) {a t Λ : ℝ} (ha : 0 < a) (ht : 0 < t) (hΛ : 0 < Λ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Ici 0)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s * (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
      centralSignedScalarAnalyticFamily ε a t r b
        ((s : ℂ) + Complex.I * u) ξ)).im) (𝓝[>] 0)
      (𝓝 (∫ s in K, ρ s * (Real.pi * ∫ ξ,
        scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ))) := by
  apply tendsto_scalarLog_density_integral
    (centralSignedScalarAnalyticFamily_joint_measurable ε ha t r hb)
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
  · intro z ξ hξ
    unfold centralSignedScalarAnalyticFamily signedScalarAnalyticFamily
    rw [signedScalarAnalyticNumerator_compact_support ε a t hsource ξ hξ, zero_div]
  · exact hρ
  · have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K :=
      self_mem_ae_restrict hK.isClosed.measurableSet
    filter_upwards [hmem, ae_restrict_of_ae
      (centralSignedScalarAnalyticFamily_ae_traceLog_boundary ε hd ha ht hΛ
        r hr hb hsource hang)] with s hs hbnd
    exact hbnd (hKsub hs)

end HighDimensionalNeumannPolya
