module

public import HighDimensionalNeumannPolya.TrialBandAngular

/-! Cubic row moments and two-point moments share the same envelope. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace BandVolumes
variable {ε : ℝ≥0} {T t : ℝ} {e : Point d} (h : BandVolumes ε T t e)

def pairBase (ε : ℝ≥0) (e v ξ : Point d) :=
  endpointPolynomialBase ε e ξ + endpointPolynomialBase ε e (ξ+v)
def pairPolynomial (ε : ℝ≥0) (T : ℝ) (e v ξ : Point d) :=
  (1+T) * pairBase ε e v ξ
def angularMass (ε : ℝ≥0) (T : ℝ) :=
  (1+T)^3 * (frozenOverlapMassBound ε 6 T + bandConstant ε T)

theorem angularMass_nonneg (ε : ℝ≥0) (hT : 0 ≤ T) : 0 ≤ angularMass ε T :=
  mul_nonneg (by positivity) (add_nonneg (frozenOverlapMassBound_nonneg _ _ _)
    (bandConstant_nonneg _ _))

theorem pairBase_ge (ε : ℝ≥0) (e v ξ : Point d) : 1 ≤ pairBase ε e v ξ :=
  (endpointPolynomialBase_one_le ε e ξ).trans
    (le_add_of_nonneg_right (endpointPolynomialBase_nonneg _ _ _))

include h

theorem pairBounds (v ξ : Point d) :
    1 ≤ pairPolynomial ε T e v ξ ∧
    frozenXSymbol ε ((d:ℝ)/2) t ξ ≤ pairPolynomial ε T e v ξ ∧
    frozenXSymbol ε ((d:ℝ)/2) t (ξ+v) ≤ pairPolynomial ε T e v ξ := by
  have ht := h.time.trans h.top
  have hl := frozenXSymbol_le_endpointPolynomialBase ε ht h.top e
  exact ⟨one_le_mul_of_one_le_of_one_le (by linarith) (pairBase_ge _ _ _ _),
    (hl ξ).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (endpointPolynomialBase_nonneg _ _ _)) (by positivity)),
    (hl (ξ+v)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (endpointPolynomialBase_nonneg _ _ _)) (by positivity))⟩

theorem weighted_overlap (i : SignedSlot d) (v : Point d) {f : Point d → ℝ}
    (hf : IntegrableOn f (frozenSupportIntersection ε t v))
    (hb : ∀ ξ ∈ frozenSupportIntersection ε t v,
      |f ξ| ≤ slotSymbol i ξ^2 * pairPolynomial ε T e v ξ^3) :
    (∫ ξ in frozenSupportIntersection ε t v, f ξ) ≤
      angularMass ε T * (slotDecay (1/64) i * bandDecay ε v) * unitWeyl d := by
  let A := frozenSupportIntersection ε t v
  let c := (1+T)^3
  have ht := h.time.trans h.top
  have hc : 0 < c := by unfold c; positivity
  have hm := measurableSet_frozenSupportIntersection ε t v
  have hi := (hf.integrable_indicator hm).div_const c
  have he (ξ : Point d) :
      (A.indicator f ξ / c)^2 ≤ frozenPolynomialOverlap ε 6 t e v ξ * angularWeight ε t e i ξ := by
    have hn := mul_nonneg (frozenPolynomialOverlap_nonneg ε 6 t e v ξ)
      (angularWeight_nonneg ε t e i ξ)
    by_cases hh : ξ ∈ A
    · rw [indicator_of_mem hh]
      have hd := hb ξ hh
      by_cases hz : ξ ∈ slotBand i
      · have hu := (h.pairBounds v ξ).1
        have hl := hd.trans (mul_le_of_le_one_left
          (pow_nonneg (zero_le_one.trans hu) _) (slotSymbol_sq i ξ))
        rw [pairPolynomial,mul_pow] at hl
        have hs : |f ξ/c| ≤ pairBase ε e v ξ ^ 3 := by
          rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
          exact hl
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans ?_
        rw [← pow_mul,show 3*2=(6:ℕ) by decide]
        have hu' : pairBase ε e v ξ ^ 6 = frozenPolynomialOverlap ε 6 t e v ξ :=
          (indicator_of_mem hh (fun x => pairBase ε e v x ^ 6)).symm
        rw [hu']
        exact le_mul_of_one_le_right (frozenPolynomialOverlap_nonneg _ _ _ _ _ _)
          (angularWeight_ge hh.1 hz)
      · rw [slotBand_zero i hz,zero_pow (by decide : 2 ≠ 0),zero_mul,abs_nonpos_iff] at hd
        rw [hd,zero_div,zero_pow (by decide : 2 ≠ 0)]
        exact hn
    · rw [indicator_of_notMem hh,zero_div,zero_pow (by decide : 2 ≠ 0)]
      exact hn
  have hu := h.product_integral hi i v he
  rw [integral_div,integral_indicator hm,div_le_iff₀ hc] at hu
  exact hu.trans_eq (by unfold c angularMass; ring)

end BandVolumes
end HighDimensionalNeumannPolya
