module

public import HighDimensionalNeumannPolya.SharpMomentCompression

/-! The opposite, convexity direction of the compressed moment inequality. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {q : ℝ}

theorem momentMultiplier_diagonal_ge (hq : 0 < q) (a : ℝ) (v : FreeL2 d) :
    truncatedMoment q (a ^ 2) * ‖v‖ ^ 2 +
      momentSlope q (a ^ 2) * (‖sharpX d v‖ ^ 2 - a ^ 2 * ‖v‖ ^ 2) ≤
        realDiagonal (momentMultiplier d hq) (sharpK d v) := by
  let R := truncatedMoment q (a ^ 2) - momentSlope q (a ^ 2) * a ^ 2
  let S := momentSlope q (a ^ 2)
  have h₀ := integrable_norm_sq v
  have h₂ := sharpX_norm_sq_integral v
  have h₃ := momentMultiplier_sandwich hq v
  have hle := integral_mono ((h₀.const_mul R).add (h₂.1.const_mul S)) h₃.1
    (fun ξ => by
      change R * ‖v ξ‖ ^ 2 + S * (positiveShell d 0 ξ ^ 2 * ‖v ξ‖ ^ 2) ≤
        truncatedMoment q (positiveShell d 0 ξ ^ 2) * ‖v ξ‖ ^ 2
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (truncatedMoment_tangent q (a ^ 2) (positiveShell d 0 ξ ^ 2)) (sq_nonneg _))
      dsimp only [R, S]
      ring)
  rw [integral_add' (h₀.const_mul R) (h₂.1.const_mul S), integral_const_mul,
    integral_const_mul, freeL2_norm_sq_integral, ← h₂.2] at hle
  rw [h₃.2]
  refine le_trans (le_of_eq ?_) hle
  dsimp only [R, S]
  ring

namespace TraceEigenbasis

variable {Ω : Opens (Point d)} (e : TraceEigenbasis (sharpC Ω))

theorem momentCompression_ge (hq : 0 < q) (i : e.ι) :
    truncatedMoment q (e.val i ^ 2) + momentSlope q (e.val i ^ 2) * e.varianceEntry i ≤
      realDiagonal (sharpC Ω * momentMultiplier d hq) (e.b i) := by
  have ha := e.nonneg (sharpC_positive Ω) i
  rw [realDiagonal_mul_of_eigen_left (sharpC_positive Ω).isSymmetric (e.eigen i)]
  rcases ha.eq_or_lt with hz|ha'
  · rw [e.varianceEntry_zero hz.symm, ← hz, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
      truncatedMoment_at_zero, add_zero]
  obtain ⟨hn, hk, _, h₂⟩ := e.compressed_vector i
  have h := momentMultiplier_diagonal_ge hq (e.val i) ((positionProjection Ω * sharpK d) (e.b i))
  rw [hk, realDiagonal_real_smul, hn, h₂] at h
  rw [e.varianceEntry_eq]
  apply (mul_le_mul_iff_right₀ ha').mp
  linarith only [h]

end TraceEigenbasis

end HighDimensionalNeumannPolya
