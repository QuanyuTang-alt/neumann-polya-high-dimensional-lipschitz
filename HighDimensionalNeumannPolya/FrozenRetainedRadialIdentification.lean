module

public import HighDimensionalNeumannPolya.RetainedOriginalAngularMixing
public import HighDimensionalNeumannPolya.RetainedSupportEnvelopes
public import HighDimensionalNeumannPolya.RawRetainedRadialNumerator

/-!
The original frozen retained coefficient is exactly a shifted original
radial profile, multiplied by the original angular cutoff and the actual
inverse denominator power. Compact envelopes are removed only where
they equal one, preserving the retained angular cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal InnerProductSpace ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem retainedNumeratorProfile_zero_below {a x : ℝ} (ha : 0 < a) (hx : x < 0)
    (R : ℝ) (z : FixedProductRetainedPowers) :
    retainedNumeratorProfile a R z x = 0 := by
  have hk : FrozenTrial.cutoffRoot a x = 0 :=
    FrozenTrial.cutoffRoot_zero ha (by linarith only [ha, hx])
  simp only [retainedNumeratorProfile, hk, pow_succ, zero_mul, mul_zero]

theorem retainedNumeratorProfile_zero_above (a : ℝ) {R x : ℝ} (hx : R + 1 ≤ x)
    (z : FixedProductRetainedPowers) (hq : 0 < z.q) :
    retainedNumeratorProfile a R z x = 0 := by
  have hρ : Real.smoothTransition (x - R) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [hx])
  simp only [retainedNumeratorProfile, hρ, sub_self, zero_pow (Nat.ne_of_gt hq), mul_zero]

variable {d : ℕ}

theorem frozenRetained_envelope_numerator (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    {R T G t : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G)
    (ht : 0 ≤ t) (htT : t ≤ T) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) (hq : 0 < z.q) (s : ℝ) :
    separatedScalarEnvelope (retainedRadialEnvelope R T G)
      (retainedAngularEnvelope G) (retainedParameterEnvelope ε T)
        (frozenScalarCoordinates ε t r y s) *
      retainedNumeratorProfile a R z (s + t + physicalRegularization ε y) =
        retainedGBump G (physicalRegularization ε y) *
          retainedNumeratorProfile a R z (s + t + physicalRegularization ε y) := by
  let x := s + t + physicalRegularization ε y
  by_cases hf : retainedNumeratorProfile a R z x = 0
  · change _ * retainedNumeratorProfile a R z x = _ * retainedNumeratorProfile a R z x
    rw [hf, mul_zero, mul_zero]
  by_cases hg : G + 1 ≤ physicalRegularization ε y
  · have hb := retainedGBump_zero hg
    change (_ * (_ * retainedGBump G (physicalRegularization ε y)) * _) * _ = _
    simp only [hb, mul_zero, zero_mul]
  have hx : 0 ≤ x := by
    by_contra hn
    exact hf (retainedNumeratorProfile_zero_below ha (lt_of_not_ge hn) R z)
  have hxR : x ≤ R + 1 := by
    by_contra hn
    exact hf (retainedNumeratorProfile_zero_above a (le_of_not_ge hn) z hq)
  have hgn : 0 ≤ physicalRegularization ε y :=
    regularization_nonneg ε (momentumToFrequency y)
  have hℓ := modulation_inner_le_regularization ε r (momentumToFrequency y) hr
  rw [physicalMomentum_momentumToFrequency] at hℓ
  have hnr := norm_translation_le ε r hr
  have hβ : ‖r‖ ^ 2 ≤ 4 * (ε : ℝ) ^ 2 := by
    nlinarith only [hnr, norm_nonneg r, ε.coe_nonneg]
  have he := retained_envelopes_on_scalar_box ε hR hT hG
    (frozenScalarCoordinates ε t r y s)
    (by change 0 ≤ s + physicalRegularization ε y + t
        dsimp only [x] at hx
        linarith only [hx])
    (by change s + physicalRegularization ε y + t ≤ R + 1
        dsimp only [x] at hxR
        linarith only [hxR])
    hgn (lt_of_not_ge hg).le hℓ ht htT (sq_nonneg ‖r‖) hβ
  rw [he]
  rfl

def frozenRetainedRadialCoefficient (ε : ℝ≥0) (t G : ℝ) (r y : Point d)
    (z : FixedProductRetainedPowers) : ℝ :=
  retainedGBump G (physicalRegularization ε y) *
    inversePowerProfile z.powers.j (gaussianFrozenDenominator ε t r y)

theorem frozenRetainedOriginalSymbol_eq_shiftedRadial (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) {R T G t : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G) (hδt : δ ≤ t) (htT : t ≤ T)
    (r y : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) (hq : 0 < z.q) (ξ : Point d) :
    (frozenRetainedOriginalSymbol ε ha hδ t R r y z
      (retainedRadialEnvelope R T G) (retainedAngularEnvelope G)
        (retainedParameterEnvelope ε T)).symbol ξ =
      (boundedSymbolRealScale (frozenRetainedRadialCoefficient ε t G r y z)
        ((rawRetainedRadialProfile ha R z hq).symbol
          (t + physicalRegularization ε y))).symbol ξ := by
  rw [frozenRetainedOriginalSymbol_value ε ha hδ hδt R r y hr z]
  have he := frozenRetained_envelope_numerator ε ha hR hT hG (hδ.le.trans hδt)
    htT r y hr z hq (shellX d 0 ξ)
  change ((separatedScalarEnvelope (retainedRadialEnvelope R T G)
    (retainedAngularEnvelope G) (retainedParameterEnvelope ε T)
      (frozenScalarCoordinates ε t r y (shellX d 0 ξ)) *
    (retainedNumeratorProfile a R z (shellX d 0 ξ + t + physicalRegularization ε y) *
      inversePowerProfile z.powers.j (gaussianFrozenDenominator ε t r y)) : ℝ) : ℂ) = _
  rw [← mul_assoc, he]
  have hx : shellX d (t + physicalRegularization ε y) ξ =
      shellX d 0 ξ + t + physicalRegularization ε y := by
    unfold shellX
    ring
  change ((_ * _ * _ : ℝ) : ℂ) =
    (frozenRetainedRadialCoefficient ε t G r y z : ℂ) *
      (retainedNumeratorProfile a R z (shellX d (t + physicalRegularization ε y) ξ) : ℂ)
  rw [hx, frozenRetainedRadialCoefficient, ← Complex.ofReal_mul]
  congr 1
  ring

end HighDimensionalNeumannPolya
