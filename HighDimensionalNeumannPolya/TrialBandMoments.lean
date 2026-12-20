module

public import HighDimensionalNeumannPolya.TrialBandOverlap

/-! Bounds for the three actual endpoint functions and for the first
commutator's displaced endpoint product. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace BandVolumes
variable {ε : ℝ≥0} {T t : ℝ} {e : Point d} (h : BandVolumes ε T t e)

theorem intersection_compact (ε : ℝ≥0) (t : ℝ) (v : Point d) :
    IsCompact (frozenSupportIntersection ε t v) := by
  rw [trialBand_intersection]
  exact (trialBand_compact ε t).inter_right ((trialBand_compact ε t).isClosed.preimage
    (continuous_id.add continuous_const))

theorem mass_identity (ε : ℝ≥0) (t : ℝ) :
    frozenSupportIntersection (d:=d) ε t 0 = trialBand ε t := by
  ext
  simp [frozenSupportIntersection,trialBand]

include h

theorem root_pair_le (a : ℝ) (i : SignedSlot d) (v ξ : Point d) (hξ : ξ ∈ trialBand ε t) :
    slotRoot ε a t i ξ ^ 2 ≤ slotSymbol i ξ^2 * pairPolynomial ε T e v ξ := by
  rw [slotRoot,mul_pow]
  exact mul_le_mul_of_nonneg_left ((trialBand_root_sq ε a t hξ).trans
    (h.pairBounds v ξ).2.1) (sq_nonneg _)

theorem endpoint (a : ℝ) (i : SignedSlot d) {F : Point d → ℝ} (hc : Continuous F)
    (hf : ∀ ξ ∈ trialBand ε t, |F ξ| ≤ pairPolynomial ε T e 0 ξ) :
    (∫ ξ in trialBand ε t, (slotRoot ε a t i ξ * F ξ)^2) ≤
      angularMass ε T * slotDecay (1/64) i * unitWeyl d := by
  have hi : IntegrableOn (fun ξ => (slotRoot ε a t i ξ * F ξ)^2) (trialBand ε t) := (((slotRoot_continuous ε a t i).mul hc).pow 2).continuousOn.integrableOn_compact
    (trialBand_compact ε t)
  rw [← mass_identity ε t] at hi ⊢
  have he : bandDecay ε (0:Point d) = 1 := by simp [bandDecay,momentumLength]
  refine (h.weighted_overlap i 0 hi ?_).trans_eq (by rw [he,mul_one])
  intro ξ hx
  rw [abs_of_nonneg (sq_nonneg _),mul_pow,← sq_abs (F ξ)]
  exact (mul_le_mul (h.root_pair_le a i 0 ξ hx.1)
    (pow_le_pow_left₀ (abs_nonneg _) (hf ξ hx.1) 2) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (zero_le_one.trans (h.pairBounds 0 ξ).1))).trans_eq (by ring)

theorem endpoint_root (a : ℝ) (i : SignedSlot d) :
    (∫ ξ in trialBand ε t, slotRoot ε a t i ξ ^ 2) ≤
      angularMass ε T * slotDecay (1/64) i * unitWeyl d := by
  simpa only [mul_one] using h.endpoint a i (continuous_const (y:=(1:ℝ)))
    fun ξ _ => by simpa only [abs_one] using (h.pairBounds 0 ξ).1

theorem endpoint_x (a : ℝ) (i : SignedSlot d) :
    (∫ ξ in trialBand ε t, (slotRoot ε a t i ξ*frozenXSymbol ε ((d:ℝ)/2) t ξ)^2) ≤
      angularMass ε T * slotDecay (1/64) i * unitWeyl d :=
  h.endpoint a i (frozenXSymbol_continuous ε _ t) fun ξ hx => by
    rw [abs_of_nonneg hx]
    exact (h.pairBounds 0 ξ).2.1

theorem endpoint_three (a : ℝ) (i : SignedSlot d) :
    (∫ ξ in trialBand ε t, (slotRoot ε a t i ξ * frozenRootSymbol ε a t ξ^2)^2) ≤
      angularMass ε T * slotDecay (1/64) i * unitWeyl d :=
  h.endpoint a i ((trialRoot_continuous ε a t).pow 2) fun ξ hx => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (trialBand_root_sq ε a t hx).trans (h.pairBounds 0 ξ).2.1

theorem endpoint_overlap (a : ℝ) (i : SignedSlot d) (v : Point d) :
    (∫ ξ in frozenSupportIntersection ε t v,
      slotRoot ε a t i ξ ^ 2 * (frozenRootSymbol ε a t (ξ+v)^2)^2) ≤
        angularMass ε T * (slotDecay (1/64) i * bandDecay ε v) * unitWeyl d := by
  refine h.weighted_overlap i v ((Continuous.continuousOn ?_).integrableOn_compact
    (intersection_compact ε t v)) ?_
  · exact ((slotRoot_continuous ε a t i).pow _).mul
      ((((trialRoot_continuous ε a t).comp (continuous_id.add continuous_const)).pow 2).pow 2)
  intro ξ hx
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul (h.root_pair_le a i v ξ hx.1) (pow_le_pow_left₀
    (sq_nonneg _) ((trialBand_root_sq ε a t hx.2).trans (h.pairBounds v ξ).2.2) 2)
      (sq_nonneg _) (mul_nonneg (sq_nonneg _) (zero_le_one.trans (h.pairBounds v ξ).1))
        ).trans_eq (by ring)

end BandVolumes
end HighDimensionalNeumannPolya
