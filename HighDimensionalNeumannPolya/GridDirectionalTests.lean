module

public import HighDimensionalNeumannPolya.GridIntegralTests

/-! Verifying the displacement integral tests for the particular
rotated data. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace BandVolumes
variable {ε : ℝ≥0} {T t : ℝ} {e : Point d} (h : BandVolumes ε T t e)
open GridPrecision
variable {P : GridPrecision} {C : GridSource d} {U : OrthogonalFrame d}
  (hr : P.a = bandRate ε)
include h hr

theorem moment_below (hK : frozenOverlapMassBound ε 6 T ≤ P.K)
    (v : BoundedSymbol (Point d)) (hv : Integrable v.symbol)
    (hs : ∀ x, (starRingEnd ℂ) (v.symbol x) = v.symbol x)
    (hm : ∀ k, axisMass P.a gridHighOrder k v.symbol < C.far P.a gridHighOrder U) :
    P.MomentBelow C U ε t v.symbol := by
  intro k
  have ht := bandIntegral_axis gridHighOrder k v hv hs
    (continuous_coordinateCost _ _) (h.coordinate_integral _ _)
  rw [← hr] at ht
  have hw := unitWeyl_pos h.dim
  exact ht.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_right hK hw.le) (hm k) (axisMass_nonneg _ _ _ _) (mul_pos P.positive hw))

theorem moment_tests (hK : frozenOverlapMassBound ε 6 T ≤ P.K)
    (hC : 0 < C.S) (U : OrthogonalFrame d) :
    P.MomentBelow C U ε t (C.rotate U).p ∧
    P.MomentBelow C U ε t (C.rotate U).q ∧
    ∀ j, P.MomentBelow C U ε t ((C.rotate U).r j) := by
  have hm (k : Fin d) := C.all_lt_far h.dim hC P.rate gridHighOrder k U
  let A := C.rotate U
  exact ⟨h.moment_below hr hK (spatialCutoffPositionSymbol A.cut) A.int_p A.p_real
    (fun k => (hm k).1),h.moment_below hr hK (spatialCutoffQ0Symbol A.cut A.nonneg)
    A.int_q A.q_real (fun k => (hm k).2.1),fun j => h.moment_below hr hK
    (spatialCutoffQ1Symbol A.cut A.nonneg j) (A.int_r j) (A.r_real j) (fun k => (hm k).2.2 j)⟩

theorem line_test (hb : P.b = 1/128)
    (hK : (primaryRotationDerivativeBound:ℝ)^2 * angularMass ε T ≤ P.K)
    (hC : 0 < C.S) (a : ℝ) (U : OrthogonalFrame d)
    (i : SignedSlot d) (p : PrimaryRotationFactor d) :
    bandIntegral ε t (fun ξ η => lineWeight ε a t i p ξ η * powerKernel (C.rotate U).p ξ η) <
      (slotDecay P.b i)^2*(P.K*unitWeyl d*C.line P.a p.1.1 U) := by
  have ht := bandIntegral_axis 1 p.1.1 (spatialCutoffPositionSymbol (C.rotate U).cut)
    (C.rotate U).int_p (C.rotate U).p_real (continuous_lineWeight ε a t i p)
      (h.line_integral a i p)
  have hw := unitWeyl_pos h.dim
  have hv := slotDecay_pos (1/64) i
  rw [← hr] at ht
  have hh := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hv.le) hw.le)
    (C.p_lt_line h.dim hC P.rate p.1.1 U) (axisMass_nonneg _ _ _ _)
    (mul_pos (mul_pos P.positive hv) hw)
  refine ht.trans_lt (hh.trans_eq ?_)
  rw [hb,decay_sq]
  ring

end BandVolumes
end HighDimensionalNeumannPolya
