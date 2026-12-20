module

public import HighDimensionalNeumannPolya.FrameCompactRadialWeights

/-!
Literal products of smooth compact radial and angular weights. The
Lipschitz constant is derived from the actual bounded angular factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem boundedAngular_lipschitz_mul
    (a b : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L M : ℝ≥0}
    (ha : LipschitzWith L a) (hb : LipschitzWith M b) :
    LipschitzWith
      (⟨‖a‖ * M + ‖b‖ * L, by positivity⟩ : ℝ≥0) (a * b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |a x * b x - a y * b y| ≤
    (‖a‖ * M + ‖b‖ * L) * dist x y
  have ha' : |a x - a y| ≤ L * dist x y := by
    simpa only [Real.dist_eq] using ha.dist_le_mul x y
  have hb' : |b x - b y| ≤ M * dist x y := by
    simpa only [Real.dist_eq] using hb.dist_le_mul x y
  have hax : |a x| ≤ ‖a‖ := by
    simpa only [Real.norm_eq_abs] using a.norm_coe_le_norm x
  have hby : |b y| ≤ ‖b‖ := by
    simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm y
  calc
    _ = |a x * (b x - b y) + b y * (a x - a y)| := by congr 1; ring
    _ ≤ |a x| * |b x - b y| + |b y| * |a x - a y| := by
      simpa only [abs_mul] using abs_add_le (a x * (b x - b y)) (b y * (a x - a y))
    _ ≤ ‖a‖ * (M * dist x y) + ‖b‖ * (L * dist x y) :=
      add_le_add (mul_le_mul hax hb' (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hby ha' (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

namespace SmoothAngularRadialWeight

def mul (u w : SmoothAngularRadialWeight) : SmoothAngularRadialWeight where
  radial := u.radial.mul w.radial
  angular := u.angular * w.angular
  smooth := u.smooth.mul w.smooth
  lipschitzConstant := ⟨‖u.angular‖ * w.lipschitzConstant +
    ‖w.angular‖ * u.lipschitzConstant, by positivity⟩
  lipschitz := boundedAngular_lipschitz_mul u.angular w.angular u.lipschitz w.lipschitz

variable {d : ℕ}

theorem mul_symbol (u w : SmoothAngularRadialWeight) (ε : ℝ≥0)
    (r : Point d) (v : ℝ) (U : OrthogonalFrame d) (ξ : Point d) :
    ((u.mul w).symbol ε r v U).symbol ξ =
      (u.symbol ε r v U).symbol ξ * (w.symbol ε r v U).symbol ξ := by
  change ((u.radial.profile (shellX d v ξ) * w.radial.profile (shellX d v ξ) : ℝ) : ℂ) *
    ((u.angular (angularParameters ε r (frameIsometry U (physicalMomentum ξ))) *
      w.angular (angularParameters ε r (frameIsometry U (physicalMomentum ξ))) : ℝ) : ℂ) =
    ((u.radial.profile (shellX d v ξ) : ℂ) *
      (u.angular (angularParameters ε r (frameIsometry U (physicalMomentum ξ))) : ℂ)) *
    ((w.radial.profile (shellX d v ξ) : ℂ) *
      (w.angular (angularParameters ε r (frameIsometry U (physicalMomentum ξ))) : ℂ))
  simp only [Complex.ofReal_mul]
  ring

theorem mul_operator (u w : SmoothAngularRadialWeight) (ε : ℝ≥0)
    (r : Point d) (v : ℝ) (U : OrthogonalFrame d) :
    ((u.mul w).symbol ε r v U).operator volume =
      (u.symbol ε r v U).operator volume * (w.symbol ε r v U).operator volume := by
  rw [← boundedSymbolMul_operator]
  exact BoundedSymbol.operator_eq_of_symbol_eq _ _ _ (u.mul_symbol w ε r v U)

end SmoothAngularRadialWeight

end HighDimensionalNeumannPolya
