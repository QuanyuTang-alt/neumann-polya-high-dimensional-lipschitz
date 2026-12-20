module

public import HighDimensionalNeumannPolya.GridMassQuadrature

/-! Exact squared Hilbert–Schmidt costs for the angular and final
commutators. -/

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

theorem last_eq :
    ((Q.grid C).lastHS C ε a t i)^2 = Q.double C (commRow C.p (slotRoot ε a t i)) := by
  rw [GridBand.lastHS,GridBand.endHS,gridEntry_hs (Q.grid C).b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [gridEntry_bracket,Q.end_eval,Q.end_eval,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Q.mat_entry_norm,mul_left_comm]
  rfl

theorem piece_entry_norm (v : Point d → ℂ) (f g : Q.ι → ℝ) (k j : Q.ι) :
    ‖gridEntry (Q.grid C).b ((Q.grid C).piece f g v) k j‖^2 =
      f k ^ 2 * g j ^ 2 * ((Q.grid C).w k ^ 2 * (Q.grid C).w j ^ 2 *
        powerKernel v (Q.ξ k) (Q.ξ j)) := by
  rw [GridBand.piece,gridSandwich,gridEntry_right,gridEntry_left,
    norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Q.mat_entry_norm]
  ring

theorem first_eq (p : PrimaryRotationFactor d) :
    ((Q.grid C).firstHS C ε a t i p)^2 =
      Q.double C (fun x y => lineWeight ε a t i p x y * powerKernel C.p x y) := by
  simp only [GridBand.firstHS,GridBand.lineHS,gridEntry_hs (Q.grid C).b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [gridEntry_bracket,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Q.piece_entry_norm,Q.end_eval,Pi.mul_apply,Q.root_eval,← sq]
  change (angleValue p (Q.ξ k) - angleValue p (Q.ξ j))^2 * _ = _
  unfold lineWeight
  ring

end Quadrature
end HighDimensionalNeumannPolya
