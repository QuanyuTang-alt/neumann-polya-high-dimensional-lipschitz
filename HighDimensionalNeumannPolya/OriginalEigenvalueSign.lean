module

public import HighDimensionalNeumannPolya.RootMultiplierEigenvalueSign
public import HighDimensionalNeumannPolya.OriginalSignedAnalyticFamily

/-!
Both actual signed analytic families have the spectral direction required
at the logarithmic boundary: every eigenvalue with positive real part has
strictly negative imaginary part at an admissible positive strip height.
All numerical-range and multiplier premises are discharged here.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal Classical

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem originalAngular_eigenvalue_im_neg (ε : ℝ≥0) {δ t c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (q : Point d → ℂ) (hq : Measurable q) (b J : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hJ : ∀ ξ, J.symbol ξ = (Complex.sqrt (q ξ))⁻¹)
    (hfre : ∀ ξ, (δ / 2) ^ 2 ≤ (q ξ).re)
    (hfim : ∀ ξ ∈ originalAngularSupport ε t b, c ≤ (q ξ).im)
    (hfnorm : ∀ ξ, ‖q ξ‖ ≤ (t + 3) ^ 2 * (1 + regularization ε ξ) ^ 2)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (hZ : IsSelfAdjoint Z)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (J.operator volume * b.operator volume * Z *
      b.operator volume * J.operator volume) f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  let s := originalAngularSupport ε t b
  let F := originalAnalyticWeightSymbol (d := d) ε ((d : ℝ) / 2) t
  let q₀ : ℂ := (δ ^ 2 : ℝ) + Complex.I * c
  let K : ℝ≥0 := ⟨(t + 3) ^ 2 * (F.bound : ℝ) ^ 2, by positivity⟩
  have hK (ξ : Point d) (hξ : ξ ∈ s) : ‖q ξ‖ ≤ K := by
    have hw := originalAngularSupport_weight ε t b ξ hξ
    have hn := (Complex.re_le_norm (F.symbol ξ)).trans (F.norm_le ξ)
    have hs : (1 + regularization ε ξ) ^ 2 ≤ (F.bound : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [regularization_nonneg ε ξ])
        (by rw [← hw]; exact hn) 2
    exact (hfnorm ξ).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  apply patchedDenominator_localized_eigenvalue_im_neg volume s
    (measurableSet_originalAngularSupport ε t b) q hq q₀ K hK
    (by positivity : 0 < δ / 2) hc (fun ξ _ => hfre ξ) _ hfim _
    b J (originalAngularSupport_zero ε t b hb) hbreal (fun ξ _ => hJ ξ)
    Z hZ hf heigen hz
  · simp only [q₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    nlinarith only [sq_nonneg δ]
  · simp only [q₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, le_refl]

theorem ordinarySignedAnalyticFamily_eigenvalue_im_neg (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      l r j σ b (Complex.I * u)).operator f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  rw [ordinarySignedAnalyticFamily_eq Ω hfinite ε ha hδ hδt hl hε hεδ
    r hr j hσ hu huε b hb] at heigen
  refine originalAngular_eigenvalue_im_neg ε hδ
    (by positivity : 0 < 3 / 50 * δ * u)
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ (Complex.I * u))
    b _ hb hbreal (fun _ => rfl) ?_ ?_ ?_
    (originalSignedNumerator Ω ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) hf heigen hz
  · intro ξ
    have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ
      r ξ hr j hσ hu huε).1
    have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
    nlinarith only [h, hY, hδ]
  · intro ξ hξ
    exact (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ
      r ξ hr j hσ hu huε).2 (hangular ξ hξ.2)
  · exact fun ξ => ordinaryFrozenDenominator_norm_upper ε (hδ.trans_le hδt) hl hl₂
      hε r ξ hr j hσ hu.le huε

theorem centralSignedAnalyticFamily_eigenvalue_im_neg (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      r b ((s : ℂ) + Complex.I * u)).operator f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  rw [centralSignedAnalyticFamily_eq Ω hfinite ε ha hδ hδt hs r hr b u hb] at heigen
  refine originalAngular_eigenvalue_im_neg ε hδ hu
    (fun ξ => centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u))
    (measurable_centralFrozenDenominator ε t r ((s : ℂ) + Complex.I * u))
    b _ hb hbreal (fun _ => rfl) ?_ ?_ ?_
    (originalSignedNumerator Ω ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) hf heigen hz
  · intro ξ
    have h := centralFrozenDenominator_upper_re_lower ε t r ξ hs u
    have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
    nlinarith only [h, hY, hδ]
  · intro ξ hξ
    rw [centralFrozenDenominator_upper_im_on_central ε hd t r ξ (hangular ξ hξ.2) s u]
  · exact fun ξ => centralFrozenDenominator_norm_upper ε (hδ.trans_le hδt) hs hs₂
      (by rwa [abs_of_pos hu]) hε r ξ hr

end HighDimensionalNeumannPolya
