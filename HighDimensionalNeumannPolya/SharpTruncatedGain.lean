module

public import HighDimensionalNeumannPolya.SharpMomentCompression
public import HighDimensionalNeumannPolya.SharpPositiveMoment

/-!
A nonasymptotic version of the lower bound in Section 14. All errors are
expressed in terms of the full variance and its low spectral tail.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {q : ℝ}

/-- Relative trace at zero shift and with no root regularization. -/
def sharpRelative (Ω : Opens (Point d)) (f : ℝ → ℝ) : ℝ :=
  (operatorTrace (realTestOperator f (sharpZ Ω))).re -
    domainVolume (Ω : Set (Point d)) * ∫ ξ, f (positiveShell d 0 ξ ^ 2)

namespace TraceEigenbasis

variable (e : TraceEigenbasis (sharpC Ω))

theorem truncated_gain (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hq : 0 < q) (hq' : q ≤ 1 / 16) :
    (1 - 16 * q) * sharpVariance Ω - momentRemainderConstant * e.varianceTail (Real.sqrt q) ≤
      sharpRelative Ω (truncatedMoment q) := by
  let f := truncatedMoment q
  let w := fun i => momentSlope q (e.val i ^ 2)
  have hb (y) (hy : 0 ≤ y) : 0 ≤ f y ∧ f y ≤ y :=
    ⟨truncatedMoment_nonneg hq _, truncatedMoment_le hy⟩
  have hw (i) : 0 ≤ w i ∧ w i ≤ 1 := ⟨momentSlope_nonneg _ _, momentSlope_le _ _⟩
  have hm (i j) (h : e.val i ≤ e.val j) : w i ≤ w j :=
    momentSlope_mono q (pow_le_pow_left₀ (e.nonneg (sharpC_positive Ω) i) h 2)
  have hZ := e.sharp_convex_moment hfinite (truncatedMoment_smooth q).continuous
    (truncatedMoment_zero_nhds hq) hb w hw hm (fun i => truncatedMoment_tangent q _)
  have hC := sharpC_isTraceClass Ω hfinite
  have hs : Summable (fun i => f (e.val i ^ 2)) :=
    Summable.of_nonneg_of_le (fun i => (hb _ (sq_nonneg _)).1)
      (fun i => (hb _ (sq_nonneg _)).2) (e.summable_square hfinite)
  have hv : Summable (fun i => w i * e.varianceEntry i) :=
    summable_weighted_diagonal e.b w hw (hC.comp_right _)
  have ht := (e.hasSum_varianceTail hfinite (Real.sqrt q)).mul_left momentRemainderConstant
  have hall := (e.varianceEntry_hasSum hfinite).mul_left (1 - 16 * q)
  have hG : IsTraceClass (sharpC Ω * momentMultiplier d hq) := hC.comp_right _
  have hc := hasSum_realDiagonal hG e.b
  have hle : (operatorTrace (sharpC Ω * momentMultiplier d hq)).re ≤
      (∑' i, f (e.val i ^ 2)) + 2 * (∑' i, w i * e.varianceEntry i) -
        (1 - 16 * q) * sharpVariance Ω + momentRemainderConstant * e.varianceTail (Real.sqrt q) := by
    refine hasSum_le (fun i => ?_) hc (((hs.hasSum.add (hv.hasSum.mul_left 2)).sub hall).add ht)
    refine (e.momentCompression_le hq hq' i).trans_eq ?_
    dsimp only [momentVarianceCoefficient, f, w]
    split <;> ring
  rw [operatorTrace_sharpC_moment Ω hfinite hq] at hle
  unfold sharpRelative
  unfold f at hle
  linarith only [hZ, hle]

end TraceEigenbasis

namespace NormalizedDomain

def relative (X : NormalizedDomain) (f : ℝ → ℝ) : ℝ := sharpRelative X.Ω.domain f

theorem truncated_gain (X : NormalizedDomain) (hq : 0 < q) (hq' : q ≤ 1 / 16) :
    (1 - 16 * q) * varianceFactor X.p * X.B - momentRemainderConstant * X.tail (Real.sqrt q) ≤
      X.relative (truncatedMoment q) := by
  refine le_trans ?_ ((sharpBasis X.Ω.domain X.Ω.volume_lt_top).truncated_gain
    X.Ω.volume_lt_top hq hq')
  rw [mul_assoc]
  exact sub_le_sub (mul_le_mul_of_nonneg_left X.variance_gain (by linarith)) le_rfl

theorem normalized_truncated_gain (X : NormalizedDomain) (hq : 0 < q) (hq' : q ≤ 1 / 16) :
    (1 - 16 * q) * varianceFactor X.p -
      momentRemainderConstant * (X.tail (Real.sqrt q) / X.B) ≤
        X.relative (truncatedMoment q) / X.B := by
  rw [le_div_iff₀ X.B_pos, sub_mul, mul_assoc momentRemainderConstant, div_mul_cancel₀ _ X.B_pos.ne']
  exact X.truncated_gain hq hq'

end NormalizedDomain

end HighDimensionalNeumannPolya
