module

public import HighDimensionalNeumannPolya.ScalarRationalBoundaryIntegrability

/-!
The actual complex classical trace-log integrals have the required
boundary imaginary parts. Both conclusions are stated after averaging
away level equalities, with no exceptional-set hypothesis left to assume.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedScalarAnalyticFamily_ae_traceLog_boundary (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    ∀ᵐ s : ℝ ∂volume, |s| ≤ ε * decayWeight j.val →
      Tendsto (fun u : ℝ => (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b ((s : ℂ) + Complex.I * u) ξ)).im)
        (𝓝[>] 0)
        (𝓝 (Real.pi * ∫ ξ, scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ)) := by
  filter_upwards [ordinarySignedScalarAnalyticFamily_ae_im_integral_boundary
    ε ha hδ hδt hl hΛ hε hεδ r hr j hσ hb hsource hang] with s hs
  intro hsbound
  apply (hs hsbound).congr'
  filter_upwards [ordinarySignedScalarAnalyticFamily_eventually_log_integrable ε ha hδ hδt
    hl hΛ hε hεδ r hr j hσ hsbound hb hsource hang] with u hu
  exact integral_im hu

theorem centralSignedScalarAnalyticFamily_ae_traceLog_boundary (ε : ℝ≥0) (hd : 0 < d)
    {a t Λ : ℝ} (ha : 0 < a) (ht : 0 < t) (hΛ : 0 < Λ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    ∀ᵐ s : ℝ ∂volume, 0 ≤ s →
      Tendsto (fun u : ℝ => (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
        centralSignedScalarAnalyticFamily ε a t r b ((s : ℂ) + Complex.I * u) ξ)).im)
        (𝓝[>] 0)
        (𝓝 (Real.pi * ∫ ξ, scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ)) := by
  filter_upwards [centralSignedScalarAnalyticFamily_ae_im_integral_boundary
    ε hd ha ht hΛ r hr hb hsource hang] with s hs
  intro hsnonneg
  apply (hs hsnonneg).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact integral_im (centralSignedScalarAnalyticFamily_log_integrable
    ε hd ha ht hsnonneg hu hΛ r hr hb hsource hang)

theorem tendsto_normalized_scalar_boundary {ι : Type*} {l : Filter ι}
    {F : ι → ℝ} {C : ℝ} (hF : Tendsto F l (𝓝 (Real.pi * C))) (V : ℝ) :
    Tendsto (fun i => V * F i / Real.pi) l (𝓝 (V * C)) := by
  have hh := (hF.const_mul V).div_const Real.pi
  have he : V * (Real.pi * C) / Real.pi = V * C := by
    rw [mul_left_comm V Real.pi C, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  simpa only [he] using hh

end HighDimensionalNeumannPolya
