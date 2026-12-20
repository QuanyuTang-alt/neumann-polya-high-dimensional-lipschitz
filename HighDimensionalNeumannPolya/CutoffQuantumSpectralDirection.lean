module

public import HighDimensionalNeumannPolya.CutoffSignedAnalyticFamilies
public import HighDimensionalNeumannPolya.OriginalRealSelfAdjoint
public import HighDimensionalNeumannPolya.OriginalEigenvalueSign

/-!
Real self-adjointness, positive resolvents, and the upper-strip eigenvalue
direction for the literal spatial-cutoff quantum families. The fixed
numerator is the manuscript's actual `originalCutoffNumerator`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem ordinaryCutoffSignedAnalyticFamily_real_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ)
    (r : Point d) (j : Fin d) (σ s : ℝ) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha ht
      l r j σ b (s : ℂ)).operator := by
  simp only [ordinaryCutoffSignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalCutoffTraceNumerator]
  exact (originalCutoffNumerator_selfAdjoint hf hL ε ha ht).conjugate_self
    (ordinaryLocalizedAnalyticFamily_real_selfAdjoint ε t l r j σ s b hb)

theorem centralCutoffSignedAnalyticFamily_real_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (r : Point d) (s : ℝ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (centralCutoffSignedAnalyticFamily hf hL hfinite ε ha ht
      r b (s : ℂ)).operator := by
  simp only [centralCutoffSignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalCutoffTraceNumerator]
  exact (originalCutoffNumerator_selfAdjoint hf hL ε ha ht).conjugate_self
    (centralLocalizedAnalyticFamily_real_selfAdjoint ε t r s b hb)

theorem ordinaryCutoffSignedAnalyticFamily_shifted_resolvent
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    let T := (Λ⁻¹ : ℂ) • (ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) l r j σ b ((s : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - T) ∧ ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hh := ordinaryShiftedFixedNumerator_weighted_resolvent ε (Λ := Λ) hδ hδt hl hl₂
    hε hεδ r hr j hσ hs hu huε b hb hbreal hang
    (originalCutoffNumerator hf hL ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt))
  dsimp only at hh ⊢
  rw [ordinaryCutoffSignedAnalyticFamily_shifted_eq hf hL hfinite ε ha hδ hδt
    hl hε hεδ r hr j hσ hs hu.le huε b hb]
  exact hh

theorem centralCutoffSignedAnalyticFamily_resolvent
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    let T := (Λ⁻¹ : ℂ) • (centralCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) r b ((s : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - T) ∧ ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / u := by
  have hh := centralFixedNumerator_weighted_resolvent ε hd (Λ := Λ) hδ hδt hs hs₂ hε hu hu₂
    r hr b hb hbreal hang (originalCutoffNumerator hf hL ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt))
  dsimp only at hh ⊢
  rw [centralCutoffSignedAnalyticFamily_eq hf hL hfinite ε ha hδ hδt hs r hr b u hb]
  exact hh

theorem ordinaryCutoffSignedAnalyticFamily_shifted_eigenvalue_im_neg
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    {z : ℂ} {v : FreeL2 d} (hv : v ≠ 0)
    (heigen : (ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) l r j σ b ((s : ℂ) + Complex.I * u)).operator v = z • v)
    (hz : 0 < z.re) : z.im < 0 := by
  rw [ordinaryCutoffSignedAnalyticFamily_shifted_eq hf hL hfinite ε ha hδ hδt
    hl hε hεδ r hr j hσ hs hu.le huε b hb] at heigen
  rw [boundedSymbol_operator_mul_comm volume b] at heigen
  simp only [mul_assoc] at heigen
  rw [boundedSymbol_operator_mul_comm volume
    (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu.le huε) b] at heigen
  refine originalAngular_eigenvalue_im_neg ε hδ (by positivity : 0 < 3 / 50 * δ * u)
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((s : ℂ) + Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ ((s : ℂ) + Complex.I * u))
    b (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu.le huε) hb hbreal (fun _ => rfl) ?_ ?_ ?_
    (originalCutoffNumerator hf hL ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)) hv ?_ hz
  · exact fun ξ => ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl
      hε hεδ r ξ hr j hσ hs hu.le huε
  · intro ξ hξ
    exact (ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl hε hεδ
      r ξ hr j hσ hs hu.le huε).2 (hang ξ hξ.2)
  · exact fun ξ => ordinaryFrozenDenominator_shifted_norm_upper ε (hδ.trans_le hδt)
      hl hl₂ hε r ξ hr j hσ hs hu.le huε
  · simpa only [mul_assoc] using heigen

theorem centralCutoffSignedAnalyticFamily_eigenvalue_im_neg
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    {z : ℂ} {v : FreeL2 d} (hv : v ≠ 0)
    (heigen : (centralCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) r b ((s : ℂ) + Complex.I * u)).operator v = z • v)
    (hz : 0 < z.re) : z.im < 0 := by
  rw [centralCutoffSignedAnalyticFamily_eq hf hL hfinite ε ha hδ hδt hs
    r hr b u hb] at heigen
  rw [boundedSymbol_operator_mul_comm volume b] at heigen
  simp only [mul_assoc] at heigen
  rw [boundedSymbol_operator_mul_comm volume
    (centralUpperInverseRootSymbol ε hδ hδt hs r hr u) b] at heigen
  refine originalAngular_eigenvalue_im_neg ε hδ hu
    (fun ξ => centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u))
    (measurable_centralFrozenDenominator ε t r ((s : ℂ) + Complex.I * u))
    b (centralUpperInverseRootSymbol ε hδ hδt hs r hr u)
    hb hbreal (fun _ => rfl) ?_ ?_ ?_
    (originalCutoffNumerator hf hL ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)) hv ?_ hz
  · intro ξ
    have hh := centralFrozenDenominator_upper_re_lower ε t r ξ hs u
    have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
    nlinarith only [hh, hY, hδ]
  · intro ξ hξ
    rw [centralFrozenDenominator_upper_im_on_central ε hd t r ξ (hang ξ hξ.2) s u]
  · exact fun ξ => centralFrozenDenominator_norm_upper ε (hδ.trans_le hδt) hs hs₂
      (by rwa [abs_of_pos hu]) hε r ξ hr
  · simpa only [mul_assoc] using heigen

end HighDimensionalNeumannPolya
