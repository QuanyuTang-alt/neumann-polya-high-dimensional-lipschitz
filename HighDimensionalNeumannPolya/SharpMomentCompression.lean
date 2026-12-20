module

public import HighDimensionalNeumannPolya.TruncatedMomentSymbol
public import HighDimensionalNeumannPolya.SharpVarianceEntries

/-!
Apply the quadratic remainder to v = P √X u for each eigenvector u of C.
The first-order term integrates to zero and the second-order term is
exactly the corresponding variance entry, after division by the eigenvalue.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {q : ℝ}

theorem realDiagonal_real_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (a : ℝ) (u : H) :
    realDiagonal A ((a : ℂ) • u) = a ^ 2 * realDiagonal A u := by
  rw [realDiagonal, map_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    ← mul_assoc, ← sq, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rfl

theorem sharpX_diagonal (v : FreeL2 d) : realDiagonal (sharpX d) v = ‖sharpK d v‖ ^ 2 := by
  rw [sharpX_eq_mul, realDiagonal_square _ (sharpK_selfAdjoint d).isSymmetric]

theorem momentMultiplier_diagonal_le (hq : 0 < q) (hq' : q ≤ 1 / 16)
    {a : ℝ} (ha : 0 ≤ a) (v : FreeL2 d) :
    realDiagonal (momentMultiplier d hq) (sharpK d v) ≤
      truncatedMoment q (a ^ 2) * ‖v‖ ^ 2 +
        2 * a * momentSlope q (a ^ 2) * (realDiagonal (sharpX d) v - a * ‖v‖ ^ 2) +
        momentVarianceCoefficient q a *
          (‖sharpX d v‖ ^ 2 - 2 * a * realDiagonal (sharpX d) v + a ^ 2 * ‖v‖ ^ 2) := by
  let K := momentVarianceCoefficient q a
  let L := 2 * a * momentSlope q (a ^ 2)
  let R := truncatedMoment q (a ^ 2) - L * a + K * a ^ 2
  let S := L - K * (2 * a)
  have h₀ := integrable_norm_sq v
  have h₁ := sharpX_realDiagonal_integral v
  have h₂ := sharpX_norm_sq_integral v
  have h₃ := momentMultiplier_sandwich hq v
  have hle := integral_mono h₃.1
    (((h₀.const_mul R).add (h₁.1.const_mul S)).add (h₂.1.const_mul K))
    (fun ξ => by
      change truncatedMoment q (positiveShell d 0 ξ ^ 2) * ‖v ξ‖ ^ 2 ≤
        R * ‖v ξ‖ ^ 2 + S * (positiveShell d 0 ξ * ‖v ξ‖ ^ 2) +
          K * (positiveShell d 0 ξ ^ 2 * ‖v ξ‖ ^ 2)
      refine (mul_le_mul_of_nonneg_right
        (truncatedMoment_quadratic hq hq' ha (positiveShell_nonneg 0 ξ)) (sq_nonneg _)).trans_eq ?_
      dsimp only [R, S, K, L]
      ring)
  rw [integral_add' ((h₀.const_mul R).add (h₁.1.const_mul S)) (h₂.1.const_mul K),
    integral_add' (h₀.const_mul R) (h₁.1.const_mul S), integral_const_mul,
    integral_const_mul, integral_const_mul, freeL2_norm_sq_integral, ← h₁.2, ← h₂.2] at hle
  rw [h₃.2]
  refine hle.trans_eq ?_
  dsimp only [R, S, K, L]
  ring

namespace TraceEigenbasis

variable {Ω : Opens (Point d)} (e : TraceEigenbasis (sharpC Ω))

theorem compressed_vector (i : e.ι) :
    let v := (positionProjection Ω * sharpK d) (e.b i)
    ‖v‖ ^ 2 = e.val i ∧ sharpK d v = (e.val i : ℂ) • e.b i ∧
      realDiagonal (sharpX d) v = e.val i ^ 2 ∧
      ‖sharpX d v‖ ^ 2 = e.val i ^ 2 * realDiagonal (sharpX d) (e.b i) := by
  let v := (positionProjection Ω * sharpK d) (e.b i)
  have hK : sharpK d v = (e.val i : ℂ) • e.b i := e.eigen i
  refine ⟨?_, hK, ?_, ?_⟩
  · have h (u : FreeL2 d) : realDiagonal (sharpC Ω) u =
        ‖(positionProjection Ω * sharpK d) u‖ ^ 2 := by
      rw [realDiagonal, sharpC_gram]
      exact adjoint_comp_self_diagonal _ _
    exact (h _).symm.trans (e.diagonal i)
  · change realDiagonal (sharpX d) v = _
    rw [sharpX_diagonal, hK, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      e.norm_eq_one, mul_one, sq_abs]
  · change ‖sharpX d v‖ ^ 2 = _
    rw [sharpX_diagonal, sharpX_eq_mul, mul_apply_eq_comp, hK, map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem momentCompression_le (hq : 0 < q) (hq' : q ≤ 1 / 16) (i : e.ι) :
    realDiagonal (sharpC Ω * momentMultiplier d hq) (e.b i) ≤
      truncatedMoment q (e.val i ^ 2) + momentVarianceCoefficient q (e.val i) * e.varianceEntry i := by
  have ha := e.nonneg (sharpC_positive Ω) i
  rw [realDiagonal_mul_of_eigen_left (sharpC_positive Ω).isSymmetric (e.eigen i)]
  rcases ha.eq_or_lt with hz|ha'
  · rw [e.varianceEntry_zero hz.symm, ← hz, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
      truncatedMoment_at_zero, add_zero]
  obtain ⟨hn, hk, h₁, h₂⟩ := e.compressed_vector i
  have h := momentMultiplier_diagonal_le hq hq' ha ((positionProjection Ω * sharpK d) (e.b i))
  rw [hk, realDiagonal_real_smul, hn, h₁, h₂] at h
  rw [e.varianceEntry_eq]
  apply (mul_le_mul_iff_right₀ ha').mp
  linarith only [h]

end TraceEigenbasis

end HighDimensionalNeumannPolya
