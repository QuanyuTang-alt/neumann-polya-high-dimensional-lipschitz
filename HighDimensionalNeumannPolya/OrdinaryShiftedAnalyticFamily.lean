module

public import HighDimensionalNeumannPolya.OrdinaryShiftedDenominator
public import HighDimensionalNeumannPolya.OriginalEigenvalueSign
public import HighDimensionalNeumannPolya.RealNuclearAnalyticFamily

/-!
The literal shifted ordinary analytic family has its original inverse-root
multiplier identity, nuclear analyticity, weighted positive resolvents,
and strict negative imaginary direction for positive-real-part eigenvalues.
All denominator premises are discharged, with the frozen translation fixed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinaryFrozenDenominator_shifted_re_lower (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    (δ / 2) ^ 2 ≤ (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((s : ℂ) + Complex.I * u)).re := by
  have hh := (ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl
    hε hεδ r ξ hr j hσ hs hu huε).1
  have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
  nlinarith only [hh, hY, hδ]

def ordinaryShiftedUpperInverseRootSymbol (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    BoundedSymbol (Point d) :=
  inversePrincipalRootBoundedSymbol
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((s : ℂ) + Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ ((s : ℂ) + Complex.I * u))
    (by linarith : 0 < δ / 2)
    (fun ξ => ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl hε hεδ
      r ξ hr j hσ hs hu huε)

theorem ordinaryLocalizedAnalyticFamily_shifted_eq (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    ordinaryLocalizedAnalyticFamily ε t l r j σ b ((s : ℂ) + Complex.I * u) =
      b.operator volume *
        (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
          r hr j hσ hs hu huε).operator volume := by
  apply localizedCompactMultiplier_eq _ _ _ b _ _
    (originalAnalyticFrequencySet_zero ε t b hb)
  intro ξ
  have hbound : ∀ η : originalAnalyticFrequencySet (d := d) ε t, (δ / 2) ^ 2 ≤
      (compactOriginalOrdinary (originalAnalyticFrequencySet ε t) ε t l r j σ
        ((s : ℂ) + Complex.I * u) η).re := by
    intro η
    rw [compactOriginalOrdinary_apply]
    exact ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl hε hεδ
      r η hr j hσ hs hu huε
  rw [(uniformPrincipalRoot_inverse _ (by linarith : 0 < δ / 2) hbound).2 ξ,
    compactOriginalOrdinary_apply]
  rfl

theorem ordinaryLocalizedAnalyticFamily_shifted_analyticAt (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (ordinaryLocalizedAnalyticFamily ε t l r j σ b)
      ((s : ℂ) + Complex.I * u) :=
  ordinaryLocalizedAnalyticFamily_analyticAt ε t l r j σ b
    (by linarith : 0 < δ / 2)
    (fun ξ => ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl hε hεδ
      r ξ hr j hσ hs hu huε)

theorem ordinarySignedAnalyticFamily_shifted_nuclear_analyticAt
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b) ((s : ℂ) + Complex.I * u) := by
  have hh := ordinaryLocalizedAnalyticFamily_shifted_analyticAt ε hδ hδt hl
    hε hεδ r hr j hσ hs hu huε b
  exact TraceOperator.analyticAt_localizedSandwich _ hh hh

theorem ordinarySignedAnalyticFamily_shifted_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let J := (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu huε).operator volume
    (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      l r j σ b ((s : ℂ) + Complex.I * u)).operator =
        J * b.operator volume * originalSignedNumerator Ω ε ha (hδ.trans_le hδt) *
          b.operator volume * J := by
  simp only [ordinarySignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalSignedTraceNumerator_operator,
    ordinaryLocalizedAnalyticFamily_shifted_eq ε hδ hδt hl hε hεδ
      r hr j hσ hs hu huε b hb]
  conv_lhs => lhs; lhs; rw [boundedSymbol_operator_mul_comm volume b]
  simp only [mul_assoc]

theorem ordinary_shifted_originalAngularResolvent_bound (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (hZ : IsSelfAdjoint Z) :
    let J := ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu.le huε
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    let T := J.operator volume * b.operator volume * Z * b.operator volume * J.operator volume
    IsUnit (1 - T) ∧ ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hu₁ : u ≤ 1 / 1000 := (huε.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (decayWeight_le_one j.val) ε.coe_nonneg)).trans hε
  apply originalAngularResolvent_of_denominator ε hδ hδt
    (by positivity : 0 < 3 / 50 * δ * u) (by nlinarith only [hu₁, hδ])
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((s : ℂ) + Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ ((s : ℂ) + Complex.I * u))
    b _ hb hbreal (fun _ => rfl)
  · exact fun ξ => ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl
      hε hεδ r ξ hr j hσ hs hu.le huε
  · intro ξ hξ
    exact (ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl
      hε hεδ r ξ hr j hσ hs hu.le huε).2 (hangular ξ hξ.2)
  · exact fun ξ => ordinaryFrozenDenominator_shifted_norm_upper ε (hδ.trans_le hδt)
      hl hl₂ hε r ξ hr j hσ hs hu.le huε
  · exact hZ

theorem ordinarySignedAnalyticFamily_shifted_resolvent
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (_hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    let T := (Λ⁻¹ : ℂ) • (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b ((s : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - T) ∧ ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hZ := originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)
  have hZΛ : IsSelfAdjoint ((Λ⁻¹ : ℂ) •
      originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) := by
    have hz : IsSelfAdjoint (Λ⁻¹ : ℂ) := by simp [isSelfAdjoint_iff]
    exact hz.smul hZ
  have hh := ordinary_shifted_originalAngularResolvent_bound ε hδ hδt hl hl₂ hε hεδ
    r hr j hσ hs hu huε b hb hbreal hangular _ hZΛ
  dsimp only at hh ⊢
  rw [ordinarySignedAnalyticFamily_shifted_eq Ω hfinite ε ha hδ hδt hl hε hεδ
    r hr j hσ hs hu.le huε b hb]
  simpa only [mul_smul_comm, smul_mul_assoc] using hh

theorem ordinarySignedAnalyticFamily_shifted_eigenvalue_im_neg
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      l r j σ b ((s : ℂ) + Complex.I * u)).operator f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  rw [ordinarySignedAnalyticFamily_shifted_eq Ω hfinite ε ha hδ hδt hl hε hεδ
    r hr j hσ hs hu.le huε b hb] at heigen
  refine originalAngular_eigenvalue_im_neg ε hδ
    (by positivity : 0 < 3 / 50 * δ * u)
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((s : ℂ) + Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ ((s : ℂ) + Complex.I * u))
    b _ hb hbreal (fun _ => rfl) ?_ ?_ ?_
    (originalSignedNumerator Ω ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) hf heigen hz
  · exact fun ξ => ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl
      hε hεδ r ξ hr j hσ hs hu.le huε
  · intro ξ hξ
    exact (ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl
      hε hεδ r ξ hr j hσ hs hu.le huε).2 (hangular ξ hξ.2)
  · exact fun ξ => ordinaryFrozenDenominator_shifted_norm_upper ε (hδ.trans_le hδt)
      hl hl₂ hε r ξ hr j hσ hs hu.le huε

end HighDimensionalNeumannPolya
