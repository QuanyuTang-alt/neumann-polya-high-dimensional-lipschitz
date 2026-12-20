module

public import HighDimensionalNeumannPolya.GridLimitDiagonal
public import HighDimensionalNeumannPolya.FrozenQuantumCountMeasurability
public import HighDimensionalNeumannPolya.PhysicalInverseDenominator

/-! The inverse denominator in admissible frozen parameters, and a
uniform mesh error independent of the particular translation. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
namespace OrdinaryFrozenParameters
variable (p : OrdinaryFrozenParameters d ε)

def coords : PrimarySpace d := (p.2.val,p.1.val)

def inverse (ht : 0 < t) :=
  frozenInverseBoundedSymbol ε ((d:ℝ)/2) t p.2.val ht p.2.property.1 p.1.val p.1.property

def weight (t : ℝ) := frozenInverseSymbol ε ((d:ℝ)/2) t p.2.val p.1.val

theorem weight_pos (ht : 0 < t) (x : Point d) : 0 < p.weight t x := by
  have hd := ht.trans_le (frozenDSymbol_ge ε t p.1.val x p.1.property)
  exact inv_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd)
    (mul_nonneg p.2.property.1 (FrozenTrial.centralCutoff_nonneg _))))

theorem inverse_self (ht : 0 < t) : IsSelfAdjoint ((p.inverse ht).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ _ (fun _ => Complex.conj_ofReal _)

theorem inverse_norm (ht : 0 < t) : ‖(p.inverse ht).operator volume‖ ≤ t⁻¹ :=
  (p.inverse ht).norm_operator_le _

def meshPrice (ε : ℝ≥0) (t r : ℝ) := inverseSymbolLipschitzBound ε t * (2*Real.pi*r)

variable (ht : 0 < t) (Q : Quadrature A)

theorem replace_norm : ‖(Q.replace (p.inverse ht)).operator volume‖ ≤ t⁻¹ :=
  (Q.replace _).norm_operator_le _

theorem mesh_le (hd : 1 ≤ (d:ℝ)/2) :
    ‖(Q.replace (p.inverse ht)).operator volume - (p.inverse ht).operator volume‖ ≤
      meshPrice ε t |Q.radius| := by
  have hl := inverseSymbolLipschitzBound_nonneg ε ht
  have hn : 0 ≤ meshPrice ε t |Q.radius| := by unfold meshPrice; positivity
  apply Quadrature.operator_difference _ _ hn
  intro x
  by_cases hx : x ∈ ⋃ i, Q.cell i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [Q.replace_cell _ hi]
    change ‖(p.weight t (Q.ξ i) : ℂ) - (p.weight t x : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := frozenInverseSymbol_sub_le ε hd ht le_rfl p.2.property.1 p.2.property.2
      p.1.val (Q.ξ i) x p.1.property
    rw [norm_physicalMomentum,← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Q.near _ _ hi).trans (le_abs_self _)) (by positivity)) hl)
  rw [Q.replace_none _ hx,sub_self,norm_zero]
  exact hn

end OrdinaryFrozenParameters
end HighDimensionalNeumannPolya
