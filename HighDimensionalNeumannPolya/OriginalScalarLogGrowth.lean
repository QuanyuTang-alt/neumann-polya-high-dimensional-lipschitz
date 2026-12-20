module

public import HighDimensionalNeumannPolya.RationalScalarLogGrowth
public import HighDimensionalNeumannPolya.OrdinaryShiftedAnalyticFamily

/-!
Full logarithmic frequency-integral growth for both literal scalar
families on compact admissible real parameter supports. All denominator
bounds are discharged using the original frozen polynomials.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def scaledScalarAnalyticNumerator (ε : ℝ≥0) (a t Λ : ℝ) (b : Point d → ℝ)
    (ξ : Point d) : ℝ :=
  Λ⁻¹ * (signedScalarAnalyticNumerator ε a t b ξ).re

theorem scaledScalarAnalyticNumerator_coe (ε : ℝ≥0) (a t Λ : ℝ)
    (b : Point d → ℝ) (ξ : Point d) :
    (scaledScalarAnalyticNumerator ε a t Λ b ξ : ℂ) =
      (Λ⁻¹ : ℂ) * signedScalarAnalyticNumerator ε a t b ξ := by
  unfold scaledScalarAnalyticNumerator signedScalarAnalyticNumerator
  rw [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_inv]

theorem scaledScalarAnalyticNumerator_continuous (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t Λ : ℝ) {b : Point d → ℝ} (hb : Continuous b) :
    Continuous (scaledScalarAnalyticNumerator ε a t Λ b) :=
  continuous_const.mul (Complex.continuous_re.comp
    (continuous_signedScalarAnalyticNumerator ε ha t hb))

theorem scaledScalarAnalyticNumerator_support (ε : ℝ≥0) (a t Λ : ℝ)
    {b : Point d → ℝ}
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) :
    ∀ ξ ∉ originalAnalyticFrequencySet ε t,
      scaledScalarAnalyticNumerator ε a t Λ b ξ = 0 := by
  intro ξ hξ
  simp only [scaledScalarAnalyticNumerator,
    signedScalarAnalyticNumerator_compact_support ε a t hsource ξ hξ,
    Complex.zero_re, mul_zero]

theorem scaledScalarAnalyticNumerator_ne_zero_implies_b_ne_zero
    (ε : ℝ≥0) (a t Λ : ℝ) (b : Point d → ℝ) (ξ : Point d)
    (hN : scaledScalarAnalyticNumerator ε a t Λ b ξ ≠ 0) :
    b (physicalMomentum ξ) ≠ 0 := by
  intro hb
  apply hN
  simp only [scaledScalarAnalyticNumerator, signedScalarAnalyticNumerator, hb,
    zero_pow (by decide : 2 ≠ 0), zero_mul, Complex.ofReal_zero,
    Complex.zero_re, mul_zero]

theorem ordinarySignedScalarAnalyticFamily_compact_traceLog_growth (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) (ε * decayWeight j.val),
      Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b
          ((s : ℂ) + Complex.I * u) ξ)) ∧
      ‖∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b
          ((s : ℂ) + Complex.I * u) ξ)‖ ≤ C * (1 + |Real.log u|) := by
  have he : 0 < (ε : ℝ) * decayWeight j.val :=
    mul_pos hεpos (decayWeight_pos _)
  obtain ⟨C, hC, hg⟩ := compact_rational_scalarLog_growth
    (N := scaledScalarAnalyticNumerator ε a t Λ b)
    (q := fun p => ordinaryFrozenDenominatorPolynomial ε t l r p.2 j σ p.1)
    (scaledScalarAnalyticNumerator_continuous ε ha t Λ hb)
    (continuous_ordinaryFrozenDenominator_joint ε t l r j σ)
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
    hK he (by positivity : 0 < (δ / 2) ^ 2)
    (by positivity : 0 < 3 / 50 * δ)
    (scaledScalarAnalyticNumerator_support ε a t Λ hsource)
    (fun s hs u hu ξ _ => ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl
      hε hεδ r ξ hr j hσ (hKsub s hs) hu.1.le hu.2)
    (fun s hs u hu ξ _ hN => by
      simpa only [mul_assoc] using
        (ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl hε hεδ
          r ξ hr j hσ (hKsub s hs) hu.1.le hu.2).2
            (hang _ (scaledScalarAnalyticNumerator_ne_zero_implies_b_ne_zero
              ε a t Λ b ξ hN)))
  refine ⟨C, hC, ?_⟩
  intro s hs u hu
  simpa only [scaledScalarAnalyticNumerator_coe, ordinarySignedScalarAnalyticFamily,
    signedScalarAnalyticFamily, mul_div_assoc] using hg s hs u hu

theorem centralSignedScalarAnalyticFamily_compact_traceLog_growth (ε : ℝ≥0)
    (hd : 0 < d) {a t Λ U : ℝ} (ha : 0 < a) (ht : 0 < t) (hU : 0 < U)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Ici 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) U,
      Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) *
        centralSignedScalarAnalyticFamily ε a t r b
          ((s : ℂ) + Complex.I * u) ξ)) ∧
      ‖∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
        centralSignedScalarAnalyticFamily ε a t r b
          ((s : ℂ) + Complex.I * u) ξ)‖ ≤ C * (1 + |Real.log u|) := by
  obtain ⟨C, hC, hg⟩ := compact_rational_scalarLog_growth
    (N := scaledScalarAnalyticNumerator ε a t Λ b)
    (q := fun p => centralFrozenDenominatorPolynomial ε t r p.2 p.1)
    (scaledScalarAnalyticNumerator_continuous ε ha t Λ hb)
    (continuous_centralFrozenDenominator_joint ε t r)
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
    hK hU (sq_pos_of_pos ht) zero_lt_one
    (scaledScalarAnalyticNumerator_support ε a t Λ hsource)
    (fun s hs u _ ξ _ => (pow_le_pow_left₀ ht.le
      (frozenDSymbol_ge ε t r ξ hr) 2).trans
        (centralFrozenDenominator_upper_re_lower ε t r ξ (hKsub hs) u))
    (fun s _ u _ ξ _ hN => by
      rw [centralFrozenDenominator_upper_im_on_central ε hd t r ξ
        (hang _ (scaledScalarAnalyticNumerator_ne_zero_implies_b_ne_zero
          ε a t Λ b ξ hN)), one_mul])
  refine ⟨C, hC, ?_⟩
  intro s hs u hu
  simpa only [scaledScalarAnalyticNumerator_coe, centralSignedScalarAnalyticFamily,
    signedScalarAnalyticFamily, mul_div_assoc] using hg s hs u hu

end HighDimensionalNeumannPolya
