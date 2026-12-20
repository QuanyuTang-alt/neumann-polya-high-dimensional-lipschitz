module

public import HighDimensionalNeumannPolya.TrialBandVolumes

/-! Simultaneous angular localization and Gaussian displacement
localization, retaining half of each exponent. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace BandVolumes
variable {ε : ℝ≥0} {T t : ℝ} {e : Point d} (h : BandVolumes ε T t e)

def angularWeight (ε : ℝ≥0) (t : ℝ) (e : Point d) (i : SignedSlot d) :=
  fullBandFrequencyWeight ε 0 (fullWeightExponent ε) t e (primaryCompleteRowBand i)

theorem angularWeight_nonneg (ε : ℝ≥0) (t : ℝ) (e : Point d) (i : SignedSlot d)
    (ξ : Point d) : 0 ≤ angularWeight ε t e i ξ := by
  rw [angularWeight,fullBandFrequencyWeight_eq_indicator]
  exact indicator_nonneg (fun _ _ => fullFrequencyWeight_nonneg _ _ _ _ _ _) _

theorem angularWeight_ge {i : SignedSlot d} {ξ : Point d} (hξ : ξ ∈ trialBand ε t)
    (hi : ξ ∈ slotBand i) : 1 ≤ angularWeight ε t e i ξ := by
  have hx : 0 ≤ shellX d 0 ξ + t + regularization ε ξ := by
    rw [trialBand_iff,frozenXSymbol] at hξ
    unfold shellX
    linarith
  unfold slotBand at hi
  rw [angularWeight,fullBandFrequencyWeight_eq_indicator,indicator_of_mem hi,
    fullFrequencyWeight_eq,fullSupportedWeight,ite_eq_left hx,pow_zero,one_mul]
  exact Real.one_le_exp_iff.mpr (mul_nonneg (fullWeightExponent_pos ε).le
    (add_nonneg hx (sq_nonneg _)))

include h

theorem angularWeight_int (i : SignedSlot d) : Integrable (angularWeight ε t e i) := by
  rw [angularWeight,fullBandFrequencyWeight_eq_indicator]
  exact (integrable_fullFrequencyWeight _ _ _ _ h.scale _).indicator (slotBand_measurable i)

theorem angularWeight_mass (i : SignedSlot d) :
    (∫ ξ, angularWeight ε t e i ξ) ≤
      bandConstant ε T * slotDecay (1/64) i ^ 2 * unitWeyl d := by
  refine (h.angular (primaryCompleteRowBand i)).trans_eq ?_
  have he : slotRank i = (primaryCompleteRowBand i).card + 1 :=
    (primaryCompleteRowBand_card_index i).symm
  rw [bandConstant,slotDecay,he,Nat.cast_add,Nat.cast_one,sq,← Real.exp_add,
    mul_assoc _ (Real.exp (1/32)),← Real.exp_add]
  congr 3
  ring

theorem product_integral {f : Point d → ℝ} (hi : Integrable f) (i : SignedSlot d) (v : Point d)
    (hb : ∀ ξ, f ξ ^ 2 ≤ frozenPolynomialOverlap ε 6 t e v ξ * angularWeight ε t e i ξ) :
    (∫ ξ, f ξ) ≤ (frozenOverlapMassBound ε 6 T + bandConstant ε T) *
      (slotDecay (1/64) i * bandDecay ε v) * unitWeyl d := by
  let u := slotDecay (1/64) i
  let r := bandDecay ε v
  have hu := slotDecay_pos (1/64) i
  have hr := bandDecay_pos ε v
  have hm (ξ : Point d) : (u*r) * f ξ ≤ u^2*frozenPolynomialOverlap ε 6 t e v ξ +
      r^2*angularWeight ε t e i ξ := by
    have h₁ := frozenPolynomialOverlap_nonneg ε 6 t e v ξ
    have h₂ := angularWeight_nonneg ε t e i ξ
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (hb ξ) (by positivity : 0 ≤ u^2*r^2)).trans ?_
    rw [mul_mul_mul_comm]
    exact (by
      nlinarith only [sq_nonneg (u^2*frozenPolynomialOverlap ε 6 t e v ξ),
        sq_nonneg (r^2*angularWeight ε t e i ξ),
        mul_nonneg (mul_nonneg (sq_nonneg u) h₁) (mul_nonneg (sq_nonneg r) h₂)])
  have h₁ := (integrable_frozenPolynomialOverlap ε 6 t h.scale e v).const_mul (u^2)
  have h₂ := (h.angularWeight_int i).const_mul (r^2)
  have hh := integral_mono (hi.const_mul (u*r)) (h₁.add h₂) hm
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ (mul_pos hu hr)
  exact (hh.trans (add_le_add (mul_le_mul_of_nonneg_left (h.overlap v) (sq_nonneg u))
    (mul_le_mul_of_nonneg_left (h.angularWeight_mass i) (sq_nonneg r)))).trans_eq
    (by unfold u r; ring)

end BandVolumes
end HighDimensionalNeumannPolya
