module

public import HighDimensionalNeumannPolya.TraceQuadraticRemainder
public import HighDimensionalNeumannPolya.SharpDoubleSign
public import HighDimensionalNeumannPolya.SharpDoubleHeatTrace

/-! Upper control of the double commutator by subtracting the slope
from a linear majorant that leaves an increasing remainder. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)}

namespace TraceEigenbasis

theorem val_le_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} (e : TraceEigenbasis A) (i : e.ι) : e.val i ≤ ‖A‖ := by
  have h := A.le_opNorm (e.b i)
  rw [e.eigen, norm_smul, e.norm_eq_one, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem momentum_weighted_upper {A : FreeL2 d →L[ℂ] FreeL2 d} (e : TraceEigenbasis A)
    (hc : IsTraceClass A) (hp : A.IsPositive) (t : ℝ)
    (w : e.ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hle : ∀ i, w i ≤ L * e.val i)
    (hm : ∀ i j, e.val i ≤ e.val j → w j - w i ≤ L * (e.val j - e.val i)) :
    (∑' i, w i * realDiagonal (momentumDoubleCommutator t A) (e.b i)) ≤
      L * (operatorTrace (A * momentumDoubleCommutator t A)).re := by
  let D := momentumDoubleCommutator t A
  let M := L * ‖A‖ + 1
  have hM : 0 < M := by unfold M; positivity
  let v := fun i => (L * e.val i - w i) / M
  have hv (i) : 0 ≤ v i ∧ v i ≤ 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr (hle i)) hM.le, (div_le_one hM).mpr ?_⟩
    unfold M
    linarith only [mul_le_mul_of_nonneg_left (e.val_le_norm i) hL, (hw i).1]
  have hv' (i j) (h : e.val i ≤ e.val j) : v i ≤ v j := by
    apply div_le_div_of_nonneg_right _ hM.le
    linarith only [hm i j h]
  have hn := momentumDoubleCommutator_weighted_nonneg hc hp e t v hv hv'
  have hD : IsTraceClass D := (momentumDoubleCommutator_trace_zero t hc).1
  have hAD : IsTraceClass (A * D) := hc.comp_right _
  have hs := (summable_weighted_diagonal e.b v hv hD).hasSum.mul_left M
  have ht := ((hasSum_realDiagonal hAD e.b).mul_left L).sub
    (summable_weighted_diagonal e.b w hw hD).hasSum
  refine sub_nonneg.mp ?_
  refine (mul_nonneg hM.le hn).trans_eq (hs.unique ?_)
  refine ht.congr_fun fun i => ?_
  rw [realDiagonal_mul_of_eigen_left hp.isSymmetric (e.eigen i)]
  dsimp only [v]
  rw [← mul_assoc, mul_div_cancel₀ _ hM.ne']
  ring

variable (e : TraceEigenbasis (sharpC Ω))

theorem momentSlope_double_le (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {T : ℝ} (hT : 0 < T) :
    (∑' i, momentSlope T (e.val i ^ 2) *
        realDiagonal (momentumDoubleCommutator 0 (sharpC Ω)) (e.b i)) ≤
      momentSlopeConstant / T * (sharpDoubleTraceConstant * relativeHeatMass Ω hfinite) := by
  have hL := div_nonneg momentSlopeConstant_pos.le hT.le
  have hA := sharpC_positive Ω
  refine (e.momentum_weighted_upper (sharpC_isTraceClass Ω hfinite) hA 0
    (fun i => momentSlope T (e.val i ^ 2)) (fun i => ⟨momentSlope_nonneg _ _, momentSlope_le _ _⟩)
    hL (fun i => ?_) (fun i j => momentSlope_increase_le hT (e.nonneg hA i))).trans ?_
  · have h := momentSlope_increase_le hT (le_refl (0 : ℝ)) (e.nonneg hA i)
    simpa only [zero_pow (by decide : 2 ≠ 0),
      momentSlope_zero hT (by positivity : 0 ≤ 2 * T ^ 2), sub_zero] using h
  · exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (operatorTrace_sharpC_double_le Ω hfinite hpos hd)) hL

end TraceEigenbasis

end HighDimensionalNeumannPolya
