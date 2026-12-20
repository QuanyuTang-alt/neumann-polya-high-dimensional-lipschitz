module

public import HighDimensionalNeumannPolya.OriginalAnalyticWeight
public import HighDimensionalNeumannPolya.PatchedDenominatorResolvent

/-!
The original ordinary and central angular sandwiches have genuine
resolvents, with the manuscript's smooth weight. The estimates use the
original denominators on the support of b, without an active-coordinate
upper bound. Z may be any bounded self-adjoint numerator.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalAngularSupport (ε : ℝ≥0) (t : ℝ) (b : BoundedSymbol (Point d)) :
    Set (Point d) :=
  {ξ | 0 < frozenXSymbol ε ((d : ℝ) / 2) t ξ ∧ b.symbol ξ ≠ 0}

theorem measurableSet_originalAngularSupport (ε : ℝ≥0) (t : ℝ)
    (b : BoundedSymbol (Point d)) : MeasurableSet (originalAngularSupport ε t b) :=
  (measurableSet_lt measurable_const (frozenXSymbol_continuous ε ((d : ℝ) / 2) t).measurable).inter
    (b.measurable (measurableSet_singleton 0)).compl

theorem originalAngularSupport_zero (ε : ℝ≥0) (t : ℝ) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (ξ : Point d) (hξ : ξ ∉ originalAngularSupport ε t b) : b.symbol ξ = 0 := by
  by_cases hn : b.symbol ξ = 0
  · exact hn
  · apply hb
    apply le_of_not_gt
    intro hx
    exact hξ ⟨hx, hn⟩

theorem originalAngularSupport_weight (ε : ℝ≥0) (t : ℝ)
    (b : BoundedSymbol (Point d)) (ξ : Point d)
    (hξ : ξ ∈ originalAngularSupport ε t b) :
    ((originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).symbol ξ).re =
      1 + regularization ε ξ :=
  originalAnalyticWeight_eq ε ((d : ℝ) / 2) t ξ hξ.1.le

theorem originalAngularResolvent_of_denominator (ε : ℝ≥0) {δ t c : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hc : 0 < c) (hcδ : c ≤ δ + 1)
    (f : Point d → ℂ) (hf : Measurable f)
    (b J : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hJ : ∀ ξ, J.symbol ξ = (Complex.sqrt (f ξ))⁻¹)
    (hfre : ∀ ξ, (δ / 2) ^ 2 ≤ (f ξ).re)
    (hfim : ∀ ξ ∈ originalAngularSupport ε t b, c ≤ (f ξ).im)
    (hfnorm : ∀ ξ, ‖f ξ‖ ≤ (t + 3) ^ 2 * (1 + regularization ε ξ) ^ 2)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (hZ : IsSelfAdjoint Z) :
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    let T := J.operator volume * b.operator volume * Z * b.operator volume * J.operator volume
    IsUnit (1 - T) ∧
      ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤ (t + 3) ^ 2 / c := by
  let s := originalAngularSupport ε t b
  let F := originalAnalyticWeightSymbol (d := d) ε ((d : ℝ) / 2) t
  let q : ℂ := (δ ^ 2 : ℝ) + Complex.I * c
  have ht : 0 < t := hδ.trans_le hδt
  have hC : 0 ≤ t + 3 := by linarith
  have hq : ‖q‖ ≤ (t + 3) ^ 2 := by
    have hn : ‖q‖ ≤ δ ^ 2 + c := by
      calc
        _ ≤ ‖((δ ^ 2 : ℝ) : ℂ)‖ + ‖Complex.I * c‖ := norm_add_le _ _
        _ = _ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ), abs_of_pos hc]
    have hsq := pow_le_pow_left₀ hδ.le hδt 2
    exact hn.trans (by nlinarith only [hsq, hcδ, hδt, ht])
  let K : ℝ≥0 := ⟨(t + 3) ^ 2 * (F.bound : ℝ) ^ 2, by positivity⟩
  have hK (ξ : Point d) (hξ : ξ ∈ s) : ‖f ξ‖ ≤ K := by
    have hw := originalAngularSupport_weight ε t b ξ hξ
    have hF := F.norm_le ξ
    have hn := Complex.re_le_norm (F.symbol ξ)
    have hg := regularization_nonneg ε ξ
    have hs : (1 + regularization ε ξ) ^ 2 ≤ (F.bound : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rw [← hw]; exact hn.trans hF) 2
    exact (hfnorm ξ).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  exact patchedDenominator_localized_resolvent_bound volume s
    (measurableSet_originalAngularSupport ε t b) f hf q K hK
    (by linarith : 0 < δ / 2) (fun ξ _ => hfre ξ)
    (by
      simp only [q, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      nlinarith only [sq_nonneg δ])
    F b J (originalAnalyticWeightSymbol_real ε ((d : ℝ) / 2) t)
    (originalAnalyticWeightSymbol_ge_one ε ((d : ℝ) / 2) t)
    (originalAngularSupport_zero ε t b hb) hbreal (fun ξ _ => hJ ξ)
    Z hZ hC
    (fun ξ hξ => by rw [originalAngularSupport_weight ε t b ξ hξ]; exact hfnorm ξ)
    (fun ξ _ => by
      have hF := originalAnalyticWeightSymbol_ge_one ε ((d : ℝ) / 2) t ξ
      have hs : 1 ≤ ((F.symbol ξ).re) ^ 2 := by nlinarith only [hF]
      exact hq.trans (by nlinarith only [hs, sq_nonneg (t + 3)]))
    (c := ⟨c, hc.le⟩) hc hfim (by
      simp only [q, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]
      exact le_rfl)

theorem ordinary_originalAngularResolvent_bound (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (hZ : IsSelfAdjoint Z) :
    let J := ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    let T := J.operator volume * b.operator volume * Z * b.operator volume * J.operator volume
    IsUnit (1 - T) ∧ ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hu₁ : u ≤ 1 / 1000 := (huε.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (decayWeight_le_one j.val) ε.coe_nonneg)).trans hε
  apply originalAngularResolvent_of_denominator ε hδ hδt
    (by positivity : 0 < 3 / 50 * δ * u) (by nlinarith only [hu₁, hδ])
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ (Complex.I * u))
    b _ hb hbreal (fun _ => rfl)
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
  · exact hZ

theorem central_originalAngularResolvent_bound (ε : ℝ≥0) (hd : 0 < d)
    {δ t s u : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s) (hs₂ : s ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (hZ : IsSelfAdjoint Z) :
    let J := centralUpperInverseRootSymbol ε hδ hδt hs r hr u
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    let T := J.operator volume * b.operator volume * Z * b.operator volume * J.operator volume
    IsUnit (1 - T) ∧ ‖Ring.inverse F * relativeResolvent T * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / u := by
  apply originalAngularResolvent_of_denominator ε hδ hδt hu (by linarith : u ≤ δ + 1)
    (fun ξ => centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u))
    (measurable_centralFrozenDenominator ε t r ((s : ℂ) + Complex.I * u))
    b _ hb hbreal (fun _ => rfl)
  · intro ξ
    have h := centralFrozenDenominator_upper_re_lower ε t r ξ hs u
    have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
    nlinarith only [h, hY, hδ]
  · intro ξ hξ
    rw [centralFrozenDenominator_upper_im_on_central ε hd t r ξ
      (hangular ξ hξ.2) s u]
  · exact fun ξ => centralFrozenDenominator_norm_upper ε (hδ.trans_le hδt) hs hs₂
      (by rwa [abs_of_pos hu]) hε r ξ hr
  · exact hZ

end HighDimensionalNeumannPolya
