module

public import HighDimensionalNeumannPolya.AngularComparison
public import HighDimensionalNeumannPolya.AngularClassical
public import HighDimensionalNeumannPolya.AngularPermutation

/-! Exact classical cancellation, including the original row. -/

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
variable {a : ℝ}
open FrozenTrial
namespace AngularCountRow
variable (D : AngularCountRow d) (p : OrdinaryFrozenParameters d ε)

def meanClassical (ε : ℝ≥0) (a t l : ℝ) :=
  ∫ p, D.classicalCount p a t l ∂admissibleLaw d ε

def error (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t) (l : ℝ) (C : GridSource d) :=
  meanCount ε ht l (D.op (originalCutoffNumerator C.cut C.nonneg ε ha ht)) -
    domainVolume (C.Ω : Set (Point d)) * D.meanClassical ε a t l

theorem meanClassical_cancel (hε : 0 < (ε:ℝ)) (ha : 0 < a) (t : ℝ) (hl : 0 ≤ l) :
    (∑ i : SignedSlot d, (input i).meanClassical ε a t l) =
    ∑ i : SignedSlot d, (output i).meanClassical ε a t l := by
  unfold meanClassical
  rw [← integral_finsetSum _ (fun i _ => (input i).classical_integrable hε ha t hl),
    ← integral_finsetSum _ (fun i _ => (output i).classical_integrable hε ha t hl)]
  apply integral_congr_ae
  filter_upwards with p
  unfold classicalCount
  rw [← integral_finsetSum _ (fun i _ => ((input i).test_integrable p ha t hl).1),
    ← integral_finsetSum _ (fun i _ => ((output i).test_integrable p ha t hl).1)]
  apply integral_congr_ae
  filter_upwards with ξ
  exact sum_weights (physicalMomentum ξ) (fun z =>
    scalarBoundaryCount (z^2 * fixedClassicalValue ε a t p.2.val p.1.val ξ) l)

theorem error_cancel (hε : 0 < (ε:ℝ)) (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (C : GridSource d) :
    (∑ i : SignedSlot d, (input i).error ε ha ht l C) -
      (∑ i : SignedSlot d, (output i).error ε ha ht l C) =
      angularDifference ε ht l (originalCutoffNumerator C.cut C.nonneg ε ha ht) := by
  unfold error angularDifference
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    meanClassical_cancel hε ha t hl,sub_sub_sub_cancel_right]

theorem central_classical (a : ℝ) (ht : 0 < t) (l : ℝ) :
    (input (primaryCentralSlot (signedSteps d).length)).classicalCount p a t l =
      volume.real {ξ | l < fixedClassicalValue ε a t p.2.val p.1.val ξ} := by
  rw [← setIntegral_one_eq_measureReal,← integral_indicator (measurableSet_lt measurable_const
    (fixedClassical_continuous ε a ht p.2.property.1 p.1.val p.1.property).measurable)]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [test,value,input,incoming_central,one_pow,one_mul]
  rfl

end AngularCountRow
end HighDimensionalNeumannPolya
