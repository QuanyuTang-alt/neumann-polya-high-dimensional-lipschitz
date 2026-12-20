module

public import HighDimensionalNeumannPolya.FiniteFrequencyColumns
public import HighDimensionalNeumannPolya.ParameterSlice

/-! Columns on finite subsets of frequencies. Entries are represented
as rank-one operators on the same column space at every grid scale. -/

@[expose] public noncomputable section
open Module
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {d : ℕ} {ι ι' K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

structure FreePacket (d : ℕ) (ι K : Type) where
  p : ι → ℝ
  y : ι → Point d
  F : ι → K

namespace FreePacket

variable (D : FreePacket d ι K) (E : FreePacket d ι' J)

def block (S : Finset ι) : FrozenBlock d S (EuclideanSpace ℂ S) where
  b := EuclideanSpace.basisFun S ℂ
  p i := D.p i
  y i := D.y i
  A := 0
  self := IsSelfAdjoint.zero _

def mass (S : Finset ι) : ℝ := ∑ i ∈ S, ‖D.F i‖ ^ 2

def linkMass (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, ‖⟪D.F i, U (E.F j)⟫_ℂ‖ ^ 2

omit [InnerProductSpace ℂ K] in
theorem mass_nonneg (S : Finset ι) : 0 ≤ D.mass S := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem linkMass_nonneg (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') :
    0 ≤ D.linkMass E U S T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [CompleteSpace K] [CompleteSpace J]

def columns (S : Finset ι) := frequencyColumns (D.block S).b (fun i : S => D.F i)

theorem columns_hs (S : Finset ι) : hilbertSchmidtNorm (D.columns S) ^ 2 = D.mass S := by
  rw [columns, frequencyColumns_hs]
  exact Finset.sum_attach S (fun i => ‖D.F i‖ ^ 2)

theorem columns_interaction_hs (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') :
    hilbertSchmidtNorm (columnInteraction (D.columns S) U (E.columns T)) ^ 2 =
      D.linkMass E U S T := by
  rw [columns, columns, frequencyColumns_interaction_hs]
  unfold linkMass
  rw [← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_attach T (fun j => ‖⟪D.F i, U (E.F j)⟫_ℂ‖ ^ 2)

theorem packet_resolvent_sum (S : Finset ι) (m : ι → ℂ) (hm : ∀ i ∈ S, m i ≠ 0) :
    compressedResolvent (finiteBasisDiagonal (D.block S).b (fun i : S => m i))
      (D.columns S) =
        ∑ i ∈ S, (m i)⁻¹ • InnerProductSpace.rankOne ℂ (D.F i) (D.F i) := by
  rw [compressedResolvent, finiteBasisDiagonal_inverse (D.block S).b (fun i : S => m i) (fun i => hm i i.prop),
    ← Finset.sum_attach S]
  ext x
  simp only [ContinuousLinearMap.comp_apply, finiteBasisDiagonal, sum_apply, smul_apply,
    map_sum, map_smul, InnerProductSpace.rankOne_apply, columns, frequencyColumns_inner,
    frequencyColumns_adjoint, Finset.univ_eq_attach]

end FreePacket
end HighDimensionalNeumannPolya
