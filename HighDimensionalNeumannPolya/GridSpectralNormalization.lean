module

public import HighDimensionalNeumannPolya.GridInverseSymbol
public import HighDimensionalNeumannPolya.QuadratureCount
public import HighDimensionalNeumannPolya.FiniteCountCongruence
public import HighDimensionalNeumannPolya.GridSymbolWeights
public import HighDimensionalNeumannPolya.CountIntegration

/-! Exact congruence from the negative form used in the common grid
argument to a strict count for the normalized trial. -/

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

def normalizedRow (ht : 0 < t) (T : FreeL2 d →L[ℂ] FreeL2 d)
    (p : OrdinaryFrozenParameters d ε) :=
  let V := (p.inverse ht).operator volume
  V * T * V

def rowCount (ht : 0 < t) (T : FreeL2 d →L[ℂ] FreeL2 d) (l : ℝ)
    (p : OrdinaryFrozenParameters d ε) := upperCount (normalizedRow ht T p) l

namespace Quadrature
variable (Q : Quadrature A) (ht : 0 < t) (p : OrdinaryFrozenParameters d ε)

def diagInv (t : ℝ) (p : OrdinaryFrozenParameters d ε) :=
  basisDiag Q.basis (p.weight t ∘ Q.ξ)

def normalized (t : ℝ) (p : OrdinaryFrozenParameters d ε) (T : Q.space →L[ℂ] Q.space) :=
  Q.diagInv t p * T * Q.diagInv t p

def free (ε : ℝ≥0) (t l : ℝ) (p : PrimarySpace d) :=
  gridSquare Q.basis Q.raw.y (gridCenterWeight Q.raw.y) ε t l p

def count (ε : ℝ≥0) (t l : ℝ) (T : Q.space →L[ℂ] Q.space) (p : PrimarySpace d) :=
  negRealCount false (Q.free ε t l p - T)

include ht in
theorem inverse_identity (l : ℝ) :
    Q.diagInv t p * Q.free ε t l p.coords * Q.diagInv t p = (l:ℂ) • 1 := by
  apply basis_ext Q.basis
  intro i
  simp only [diagInv,free,gridSquare,basisDiag_mul,basisDiag_apply,smul_apply,
    one_apply_eq_self,Function.comp_apply]
  congr 2
  change p.weight t (Q.ξ i) * (l * physicalFrozenD ε t p.1.val
    (physicalMomentum (Q.ξ i)) ^ 2 + l*p.2.val * physicalCentralCutoff ((d:ℝ)/2)
      (physicalMomentum (Q.ξ i))) * p.weight t (Q.ξ i) = l
  rw [physicalFrozenD_physicalMomentum]
  let y := physicalCentralCutoff ((d:ℝ)/2) (physicalMomentum (Q.ξ i))
  have hd := ht.trans_le (frozenDSymbol_ge ε t p.1.val (Q.ξ i) p.1.property)
  have hp : 0 < (frozenDSymbol ε t p.1.val (Q.ξ i))^2 + p.2.val*y :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hd)
      (mul_nonneg p.2.property.1 (FrozenTrial.centralCutoff_nonneg _))
  have he : p.weight t (Q.ξ i)^2 *
      (frozenDSymbol ε t p.1.val (Q.ξ i)^2 + p.2.val*y) = 1 := by
    unfold OrdinaryFrozenParameters.weight frozenInverseSymbol
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  unfold y at he
  linear_combination l * he

include ht in
theorem count_eq {T : Q.space →L[ℂ] Q.space} (hs : IsSelfAdjoint T) (hl : 0 ≤ l) :
    Q.count ε t l T p.coords = upperCount (Q.lift (Q.normalized t p T)) l := by
  have hi : IsSelfAdjoint (Q.diagInv t p) := basisDiag_self _ _
  have hu : IsUnit (Q.diagInv t p) := basisDiag_unit _ (fun i => (p.weight_pos ht (Q.ξ i)).ne')
  have hf : IsSelfAdjoint (Q.free ε t l p.coords) := basisDiag_self _ _
  rw [Q.lift_count _ hl,normalized,upperCount_eq (hs.conjugate_self hi),count,negRealCount_false,
    ← finiteMatrixNegativeCount_invertible_congruence _ (hf.sub hs) _ hu,
    hi.adjoint_eq,mul_sub,sub_mul,Q.inverse_identity ht p l,finiteMatrixNegativeCount,neg_sub]

theorem normalized_lift (T : Q.space →L[ℂ] Q.space) :
    Q.lift (Q.normalized t p T) =
      (Q.replace (p.inverse ht)).operator volume * Q.lift T *
        (Q.replace (p.inverse ht)).operator volume := by
  have he (i : Q.ι) : (p.inverse ht).symbol (Q.ξ i) =
      ((p.weight t ∘ Q.ξ) i : ℂ) := rfl
  rw [normalized,diagInv,Q.lift_right he,Q.lift_left he]

end Quadrature
end HighDimensionalNeumannPolya
