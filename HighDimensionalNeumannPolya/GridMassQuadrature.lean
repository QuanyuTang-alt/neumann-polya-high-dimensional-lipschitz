module

public import HighDimensionalNeumannPolya.QuadratureSums
public import HighDimensionalNeumannPolya.GridIntegralTests

/-! The sampled root, mixed shell and cubic endpoint weights agree
with the three scalar tests on the band. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {ε : ℝ≥0} {a t : ℝ} {A : Set (Point d)}
namespace Quadrature
variable (Q : Quadrature A) (C : GridSource d)
variable (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d)

theorem x_eval (j : Q.ι) :
    gridX ε t (Q.grid C).y j = frozenXSymbol ε ((d:ℝ)/2) t (Q.ξ j) := by
  change physicalXSymbol _ _ _ (physicalMomentum (Q.ξ j)) = _
  rw [physicalXSymbol_eq,momentumToFrequency_physicalMomentum]

theorem root_eval (j : Q.ι) :
    gridRoot ε a t (Q.grid C).y j = frozenRootSymbol ε a t (Q.ξ j) :=
  congrArg (FrozenTrial.cutoffRoot a) (Q.x_eval C ε t j)

theorem end_eval (j : Q.ι) :
    (Q.grid C).endWeight ε a t i j = slotRoot ε a t i (Q.ξ j) := by
  rw [GridBand.endWeight,Pi.mul_apply,Q.root_eval]
  rfl

theorem mass_root :
    ((Q.grid C).mass ((Q.grid C).endWeight ε a t i))^2 =
      Q.single C (fun x => slotRoot ε a t i x ^ 2) :=
  Q.mass_sq C _ _ (Q.end_eval C ε a t i)

theorem mass_shell :
    let D := Q.grid C
    (D.mass (D.output i * (gridX ε t D.y * gridRoot ε a t D.y)))^2 =
      Q.single C (fun x => (slotRoot ε a t i x * frozenXSymbol ε ((d:ℝ)/2) t x)^2) := by
  refine Q.mass_sq C _ (fun x => slotRoot ε a t i x * frozenXSymbol ε ((d:ℝ)/2) t x)
    (fun j => ?_)
  rw [Pi.mul_apply,Pi.mul_apply,Q.x_eval,Q.root_eval,mul_comm (frozenXSymbol _ _ _ _),
    ← mul_assoc]
  rfl

theorem mass_cubic :
    let D := Q.grid C
    let u := gridRoot ε a t D.y
    (D.mass ((u*u) * D.endWeight ε a t i))^2 =
      Q.single C (fun x => (slotRoot ε a t i x * frozenRootSymbol ε a t x ^ 2)^2) := by
  refine Q.mass_sq C _ (fun x => slotRoot ε a t i x * frozenRootSymbol ε a t x ^ 2)
    (fun j => ?_)
  rw [Pi.mul_apply,Pi.mul_apply,Q.end_eval,Q.root_eval,sq,mul_comm]

theorem mat_entry_norm (v : Point d → ℂ) (i j : Q.ι) :
    ‖gridEntry (Q.grid C).b ((Q.grid C).mat v) i j‖^2 =
    (Q.grid C).w i ^ 2 * (Q.grid C).w j ^ 2 * powerKernel v (Q.ξ i) (Q.ξ j) := by
  rw [GridBand.mat,gridPosition_entry]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [mul_right_comm]
  rfl

theorem coordinate_moment (v : Point d → ℂ) (k : Fin d) (n : ℕ) :
    let D := Q.grid C
    gridCoordinateMoment D.b (gridAxis D.y k) (D.mat v) n =
      Q.double C (fun x y => coordinateCost k n x y * powerKernel v x y) := by
  dsimp only [gridCoordinateMoment,double]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Q.mat_entry_norm,mul_left_comm]
  rfl

end Quadrature
end HighDimensionalNeumannPolya
