module

public import HighDimensionalNeumannPolya.HilbertSchmidtNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
Elementary bounds for finite operator polynomials in the intrinsic
Hilbert--Schmidt ideal, and the scalar derivative criterion used below.
The factor two in the addition bound is harmless for local remainders.
-/

@[expose] public noncomputable section

open TopologicalSpace Filter
open scoped Topology ENNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

theorem hilbertSchmidtNorm_smul_finite {A : H →L[ℂ] K}
    (_hA : IsHilbertSchmidt A) (z : ℂ) :
    hilbertSchmidtNorm (z • A) = ‖z‖ * hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm, hilbertSchmidtSq_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidtNorm_add_le_twice {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    hilbertSchmidtNorm (A + B) ≤ 2 * (hilbertSchmidtNorm A + hilbertSchmidtNorm B) := by
  have hn := ENNReal.toReal_mono
    (show (2 * (hilbertSchmidtSq A + hilbertSchmidtSq B) : ℝ≥0∞) ≠ ⊤ from
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hA, hB⟩)).ne)
    (hilbertSchmidtSq_add_le A B)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hA.ne hB.ne, ← hilbertSchmidtNorm_sq] at hn
  nlinarith [hilbertSchmidtNorm_nonneg A, hilbertSchmidtNorm_nonneg B,
    hilbertSchmidtNorm_nonneg (A + B)]

theorem hasDerivAt_of_quadratic_remainder {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {v : F} {s C : ℝ}
    (h : ∀ᶠ x in 𝓝 s, ‖g x - g s - (x - s) • v‖ ≤ C * ‖x - s‖ ^ 2) :
    HasDerivAt g v s := by
  rw [hasDerivAt_iff_tendsto]
  apply squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))
  · filter_upwards [h] with x hx
    calc
      _ ≤ ‖x - s‖⁻¹ * (C * ‖x - s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (norm_nonneg _))
      _ = C * ‖x - s‖ := by
        by_cases he : x = s
        · simp [he]
        · have hn : ‖x - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
          field_simp
  · simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        ((show Tendsto (fun x : ℝ => x) (𝓝 s) (𝓝 s) from tendsto_id).sub
          (tendsto_const_nhds (x := s))).norm

end HighDimensionalNeumannPolya
