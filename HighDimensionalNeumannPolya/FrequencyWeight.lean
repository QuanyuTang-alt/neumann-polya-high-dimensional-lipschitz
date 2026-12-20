module

public import HighDimensionalNeumannPolya.MomentumOperators

/-!
Explicit real measurable weights bounded on a fixed frequency ball.
The accompanying operator is multiplication on the actual coefficient
space, not an independent operator supplied as a premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

structure FrequencyWeight (d : ℕ) (R : ℝ≥0) where
  symbol : Point d → ℝ
  measurable : Measurable symbol
  bound : ℝ≥0
  abs_le : ∀ ξ : Point d, ‖ξ‖ ≤ R → |symbol ξ| ≤ bound

namespace FrequencyWeight

variable {R : ℝ≥0} (a : FrequencyWeight d R)

def operator : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  frequencyMultiplier R (fun ξ => (a.symbol ξ : ℂ))
    (Complex.measurable_ofReal.comp a.measurable) a.bound (fun ξ hξ => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using a.abs_le ξ hξ)

theorem operator_coeFn (f : frequencySpace (d := d) R) :
    (a.operator f).val =ᵐ[volume] fun ξ => (a.symbol ξ : ℂ) * f.val ξ :=
  frequencyMultiplier_coeFn R _ _ _ _ f

theorem operator_selfAdjoint : IsSelfAdjoint a.operator :=
  frequencyMultiplier_selfAdjoint R _ _ _ _ (fun _ => Complex.conj_ofReal _)

theorem operator_commute_momentum (i : Fin d) :
    Commute a.operator (momentum R i) :=
  frequencyMultiplier_commute R _ _ _ _ _ _ _ _

theorem operator_commute (b : FrequencyWeight d R) : Commute a.operator b.operator :=
  frequencyMultiplier_commute R _ _ _ _ _ _ _ _

theorem operator_nonnegative (h : ∀ ξ, 0 ≤ a.symbol ξ)
    (f : frequencySpace (d := d) R) :
    0 ≤ (⟪f, a.operator f⟫_ℂ).re := by
  change 0 ≤ (⟪f.val, (a.operator f).val⟫_ℂ).re
  rw [L2.inner_def]
  change 0 ≤ RCLike.re (∫ ξ, inner ℂ (f.val ξ) ((a.operator f).val ξ))
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f.val (a.operator f).val)]
  apply integral_nonneg_of_ae
  filter_upwards [a.operator_coeFn f] with ξ hf
  rw [hf]
  have he : (inner ℂ (f.val ξ) ((a.symbol ξ : ℂ) * f.val ξ)).re =
      a.symbol ξ * ‖f.val ξ‖ ^ 2 := by
    rw [RCLike.inner_apply]
    calc
      _ = ((a.symbol ξ : ℂ) * ((starRingEnd ℂ) (f.val ξ) * f.val ξ)).re := by
        congr 1
        ring
      _ = _ := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, Complex.ofReal_re]
  change RCLike.re (inner ℂ (f.val ξ) ((a.symbol ξ : ℂ) * f.val ξ)) = _ at he
  rw [he]
  exact mul_nonneg (h ξ) (sq_nonneg _)

end FrequencyWeight

end HighDimensionalNeumannPolya.ComplexNeumann
