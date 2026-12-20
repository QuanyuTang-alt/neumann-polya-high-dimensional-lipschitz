module

public import HighDimensionalNeumannPolya.RigidCutoff
public import HighDimensionalNeumannPolya.MeanFrameComparison
public import HighDimensionalNeumannPolya.FixedSquareTrial

/-! Strict counts of the original row give lower bounds on the
whole-space index. At threshold one, the classical term is exact. -/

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
open AngularCountRow FrozenTrial
namespace GridSource
variable (C : GridSource d) {a : ℝ} {n : ℕ}

theorem relative_le (hd : 0 < d) (hp : 8 ≤ (d:ℝ)/2)
    (hε : 0 < (ε:ℝ)) (hpε : 256 * (ε:ℝ)^2 ≤ (d:ℝ)/2)
    (ha : 0 < a) (ht : 0 < t) (hat : a ≤ t) (hn : C.index ≤ n) :
    C.relativeCount ε ha ht 1 ≤
      (n:ℝ) - weyl d (domainVolume (C.Ω : Set (Point d))) ((d:ℝ)/2) := by
  let := admissibleLaw_probability d hε
  have hi := (originalRow d).count_integrable C ha ht (by linarith) hε (by norm_num : (0:ℝ)<1)
  have hj := (originalRow d).classical_integrable hε ha t (by norm_num : (0:ℝ)≤1)
  have hv : Averages (admissibleLaw d ε)
      (fun p => rowCount ht ((originalRow d).op (trial C ε ha ht).operator) 1 p -
        domainVolume (C.Ω : Set (Point d)) * (originalRow d).classicalCount p a t 1)
      (C.relativeCount ε ha ht 1) :=
    (Averages.mk hi rfl).sub ((Averages.mk hj rfl).const_mul _)
  obtain ⟨hi',he⟩ := hv
  rw [← he]
  apply le_trans _ (le_of_eq (show (∫ _ : OrdinaryFrozenParameters d ε, (n:ℝ) - weyl d
    (domainVolume (C.Ω : Set (Point d))) ((d:ℝ)/2) ∂admissibleLaw d ε) = _ by simp))
  apply integral_mono hi' (integrable_const _)
  intro p
  dsimp only
  rw [originalRow,central_classical p a ht,
    fixedClassical_freeCount ε hd _ hp hpε ha hat p.2.property.1 p.2.property.2 p.1.val p.1.property,
    input_central,rowCount,upperCount,Complex.ofReal_one,one_smul]
  refine sub_le_sub ?_ le_rfl
  have h : operatorPositiveIndex (normalizedRow ht (trial C ε ha ht).operator p - 1) ≤ n :=
    (fixedCutoffTrial_index ε C.cut C.nonneg C.fin ha ht p.2.property.1 p.1.val p.1.property).trans hn
  exact Nat.cast_le.mpr (by simpa using ENat.toNat_le_toNat h (by simp))

end GridSource
end HighDimensionalNeumannPolya
