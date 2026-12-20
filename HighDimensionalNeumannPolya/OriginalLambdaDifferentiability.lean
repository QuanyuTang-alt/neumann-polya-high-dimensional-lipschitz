module

public import HighDimensionalNeumannPolya.ShiftedOrdinaryLogUniformEstimate
public import HighDimensionalNeumannPolya.CentralLogDifferenceUniformEstimate
public import Mathlib.Analysis.Calculus.MeanValue

/-!
Actual real Lambda differentiability of both original logarithmic errors.
The scalar compact support and all positive-parameter operator resolvents
are discharged before applying the real mean value theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 1200000

theorem ordinarySignedLogAnalyticDifference_lambda_differentiable (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t T l s u σ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    DifferentiableAt ℝ (fun L : ℝ => ordinarySignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b hb hv L ((s : ℂ) + Complex.I * u)) Λ := by
  let J := ordinaryShiftedInverseRootSourceFactor hdim ε hδ hδt htT hl hl₂ hε hεδ
    r hr j hσ hs hu huε
  let ν := controlledSignedNu ε ha t b hM hb hv hd J
  let A := ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
    l r j σ (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u)
  have heq : (fun L : ℝ => ordinarySignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b hb hv L ((s : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact ordinarySignedLogAnalyticDifference_shifted_eq Ω hfinite ε ha
      (hδ.trans_le hδt) l s u σ r j b hb hv L
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  rw [heq]
  apply (hasDerivAt_spectralTraceLogDifference A hc hK hsupp _
    (domainVolume (Ω : Set (Point d))) hΛ _).differentiableAt
  · exact fun ξ => physicalOrdinaryShiftedSignedNu_noPositiveRealValue ε hδ hδt hl hε hεδ
      r hr j hσ hs hu huε a b hang (physicalMomentum ξ)
  · intro L hL
    exact (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt hl hl₂ hL
      hε hεδ r hr j hσ hs hu huε (angularBoundedSymbol b hb hv)
      (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
      (angularBoundedSymbol_real b hb hv)
      (angularBoundedSymbol_ordinary_support b hb hv j σ hang)).1

theorem centralSignedLogAnalyticDifference_lambda_differentiable (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t T s u M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu₂ : u ≤ 1 / 2) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    DifferentiableAt ℝ (fun L : ℝ => centralSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) r b hb hv L ((s : ℂ) + Complex.I * u)) Λ := by
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hdim ε hδ hδt htT hs hs₂
    (hε.trans (by norm_num)) r hr huabs
  let ν := controlledSignedNu ε ha t b hM hb hv hd J
  let A := centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
    r (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u)
  have heq : (fun L : ℝ => centralSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) r b hb hv L ((s : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact centralSignedLogAnalyticDifference_upper_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s u r b hb hv L
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  rw [heq]
  apply (hasDerivAt_spectralTraceLogDifference A hc hK hsupp _
    (domainVolume (Ω : Set (Point d))) hΛ _).differentiableAt
  · exact fun ξ => physicalCentralSignedNu_noPositiveRealValue ε (by omega)
      a t s hu r b hang (physicalMomentum ξ)
  · intro L hL
    exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε (by omega) ha hδ hδt hs hs₂
      hL hε hu hu₂ r hr (angularBoundedSymbol b hb hv)
      (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
      (angularBoundedSymbol_real b hb hv)
      (angularBoundedSymbol_central_support b hb hv hang)).1

theorem norm_sub_le_of_positive_parameter_estimate
    {f : ℝ → ℂ} {Λ₀ B Λ₁ Λ₂ : ℝ} (hΛ₀ : 0 < Λ₀) (hB : 0 ≤ B)
    (hdiff : ∀ L : ℝ, 0 < L → DifferentiableAt ℝ f L)
    (hbound : ∀ L : ℝ, Λ₀ ≤ L → ‖f L‖ + L * ‖deriv f L‖ ≤ L⁻¹ * B)
    (h₁ : Λ₀ ≤ Λ₁) (h₂ : Λ₀ ≤ Λ₂) :
    ‖f Λ₁ - f Λ₂‖ ≤ Λ₀⁻¹ ^ 2 * B * |Λ₁ - Λ₂| := by
  have hder : ∀ L ∈ Ici Λ₀, ‖deriv f L‖ ≤ Λ₀⁻¹ ^ 2 * B := by
    intro L hL
    have hLp := hΛ₀.trans_le hL
    have h := (le_add_of_nonneg_left (norm_nonneg (f L))).trans (hbound L hL)
    have hd : ‖deriv f L‖ ≤ L⁻¹ ^ 2 * B := by
      apply (mul_le_mul_iff_right₀ hLp).mp
      have he : L * (L⁻¹ ^ 2 * B) = L⁻¹ * B := by
        have hi := inv_mul_cancel₀ hLp.ne'
        calc
          _ = L⁻¹ * B * (L⁻¹ * L) := by ring
          _ = _ := by rw [hi, mul_one]
      rwa [he]
    exact hd.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hLp.le) (inv_anti₀ hΛ₀ hL) 2) hB)
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun L hL => hdiff L (hΛ₀.trans_le hL))
      hder (convex_Ici Λ₀) h₂ h₁

end HighDimensionalNeumannPolya
