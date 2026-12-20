module

public import HighDimensionalNeumannPolya.OriginalSignedNumerator
public import HighDimensionalNeumannPolya.OriginalLocalizedAnalyticFamily

/-!
The original fixed signed numerator is sandwiched by the two equal
analytic multipliers. The result is differentiable in nuclear norm
and agrees with the original upper-strip operator. Resolvents for
every positive spectral threshold have the original weighted bounds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem not_mem_spectrum_of_rescaled_unit {A : Type*} [Ring A] [Algebra ℂ A]
    (T : A) {z : ℂ} (hz : z ≠ 0) (hT : IsUnit (1 - z⁻¹ • T)) :
    z ∉ spectrum ℂ T := by
  have hscalar : IsUnit (algebraMap ℂ A z) :=
    (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ A)
  have he : algebraMap ℂ A z * (1 - z⁻¹ • T) = algebraMap ℂ A z - T := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hshift := hscalar.mul hT
  rw [he] at hshift
  exact fun h => (spectrum.mem_iff.mp h) hshift

def ordinarySignedAnalyticFamily (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d)) (z : ℂ) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  TraceOperator.localizedSandwich (originalSignedTraceNumerator Ω hfinite ε ha ht)
    (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)
    (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)

def centralSignedAnalyticFamily (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (r : Point d) (b : BoundedSymbol (Point d)) (z : ℂ) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  TraceOperator.localizedSandwich (originalSignedTraceNumerator Ω hfinite ε ha ht)
    (centralLocalizedAnalyticFamily ε t r b z)
    (centralLocalizedAnalyticFamily ε t r b z)

theorem ordinarySignedAnalyticFamily_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d)) :
    DifferentiableAt ℂ
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) l r j σ b)
        (Complex.I * u) :=
  ordinaryLocalizedAnalyticFamily_nuclear ε hδ hδt hl hε hεδ r hr j hσ hu huε b _

theorem centralSignedAnalyticFamily_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) :
    DifferentiableAt ℂ
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r b)
        ((s : ℂ) + Complex.I * u) :=
  centralLocalizedAnalyticFamily_nuclear ε hδ hδt hs r hr b u _

theorem ordinarySignedAnalyticFamily_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let J := (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hu huε).operator volume
    (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      l r j σ b (Complex.I * u)).operator =
        J * b.operator volume * originalSignedNumerator Ω ε ha (hδ.trans_le hδt) *
          b.operator volume * J := by
  simp only [ordinarySignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalSignedTraceNumerator_operator,
    ordinaryLocalizedAnalyticFamily_eq ε hδ hδt hl hε hεδ r hr j hσ hu huε b hb]
  conv_lhs => lhs; lhs; rw [boundedSymbol_operator_mul_comm volume b]
  simp only [mul_assoc]

theorem centralSignedAnalyticFamily_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ)
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let J := (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
    (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      r b ((s : ℂ) + Complex.I * u)).operator =
        J * b.operator volume * originalSignedNumerator Ω ε ha (hδ.trans_le hδt) *
          b.operator volume * J := by
  simp only [centralSignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalSignedTraceNumerator_operator,
    centralLocalizedAnalyticFamily_eq ε hδ hδt hs r hr b u hb]
  conv_lhs => lhs; lhs; rw [boundedSymbol_operator_mul_comm volume b]
  simp only [mul_assoc]

theorem ordinarySignedAnalyticFamily_resolvent (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (_hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    let T := (Λ⁻¹ : ℂ) • (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b (Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - T) ∧
      ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤
        (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hZ := originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)
  have hZΛ : IsSelfAdjoint ((Λ⁻¹ : ℂ) •
      originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) := by
    have hz : IsSelfAdjoint (Λ⁻¹ : ℂ) := by simp [isSelfAdjoint_iff]
    exact hz.smul hZ
  have h := ordinary_originalAngularResolvent_bound ε hδ hδt hl hl₂ hε hεδ r hr
    j hσ hu huε b hb hbreal hangular _ hZΛ
  dsimp only at h ⊢
  rw [ordinarySignedAnalyticFamily_eq Ω hfinite ε ha hδ hδt hl hε hεδ
    r hr j hσ hu huε b hb]
  simpa only [mul_smul_comm, smul_mul_assoc] using h

theorem centralSignedAnalyticFamily_resolvent (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs₂ : s ≤ 2) (_hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    let T := (Λ⁻¹ : ℂ) • (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b ((s : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - T) ∧
      ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤ (t + 3) ^ 2 / u := by
  have hZ := originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)
  have hZΛ : IsSelfAdjoint ((Λ⁻¹ : ℂ) •
      originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) := by
    have hz : IsSelfAdjoint (Λ⁻¹ : ℂ) := by simp [isSelfAdjoint_iff]
    exact hz.smul hZ
  have h := central_originalAngularResolvent_bound ε hd hδ hδt hs hs₂ hε hu hu₂
    r hr b hb hbreal hangular _ hZΛ
  dsimp only at h ⊢
  rw [centralSignedAnalyticFamily_eq Ω hfinite ε ha hδ hδt hs r hr b u hb]
  simpa only [mul_smul_comm, smul_mul_assoc] using h

theorem ordinarySignedAnalyticFamily_positive_not_mem_spectrum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    (Λ : ℂ) ∉ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b (Complex.I * u)).operator := by
  apply not_mem_spectrum_of_rescaled_unit _
    (by exact_mod_cast hΛ.ne')
  exact (ordinarySignedAnalyticFamily_resolvent Ω hfinite ε ha hδ hδt hl hl₂
    hΛ hε hεδ r hr j hσ hu huε b hb hbreal hangular).1

theorem centralSignedAnalyticFamily_positive_not_mem_spectrum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    (Λ : ℂ) ∉ spectrum ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b ((s : ℂ) + Complex.I * u)).operator := by
  apply not_mem_spectrum_of_rescaled_unit _
    (by exact_mod_cast hΛ.ne')
  exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt hs hs₂
    hΛ hε hu hu₂ r hr b hb hbreal hangular).1

end HighDimensionalNeumannPolya
