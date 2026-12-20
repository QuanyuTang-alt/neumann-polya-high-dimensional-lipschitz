module

public import HighDimensionalNeumannPolya.WholeSpacePerturbation

/-!
Self-adjointness of the actual whole-space numerator in both position
channels. No kernel or spectral representation is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellProfileMultiplier_selfAdjoint {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    IsSelfAdjoint (shellProfileMultiplier f C M h hf t : FreeL2 d →L[ℂ] FreeL2 d) :=
  (shellProfileSymbol f C M h hf t).operator_selfAdjoint volume
    (fun ξ => by simp only [shellProfileSymbol, Complex.conj_ofReal])

theorem edgeShellMultiplier_selfAdjoint {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (b : EdgeKind) :
    IsSelfAdjoint (edgeShellMultiplier (d := d) h hk t b) :=
  shellProfileMultiplier_selfAdjoint _ _ _

theorem channelProjection_selfAdjoint (Ω : Opens (Point d)) (b : PositionChannel) :
    IsSelfAdjoint (channelProjection Ω b) := by
  cases b with
  | inside => exact positionProjection_selfAdjoint Ω
  | outside => exact positionComplement_selfAdjoint Ω

theorem double_operator_commutator_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M R : H →L[ℂ] H} (hM : IsSelfAdjoint M) (hR : IsSelfAdjoint R) :
    IsSelfAdjoint (M * (M * R - R * M) - (M * R - R * M) * M) := by
  rw [isSelfAdjoint_iff]
  simp only [star_sub, star_mul, hM.star_eq, hR.star_eq]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

theorem shellMomentumMultiplier_selfAdjoint (t : ℝ) (i : Fin d) :
    IsSelfAdjoint ((shellMomentumSymbol t i).operator volume) := by
  apply BoundedSymbol.operator_selfAdjoint
  intro ξ
  change (starRingEnd ℂ) ({ξ : Point d | 0 < shellX d t ξ}.indicator
    (fun ξ => (physicalMomentum ξ i : ℂ)) ξ) =
      {ξ : Point d | 0 < shellX d t ξ}.indicator
        (fun ξ => (physicalMomentum ξ i : ℂ)) ξ
  by_cases hx : 0 < shellX d t ξ
  · rw [indicator_of_mem hx, Complex.conj_ofReal]
  · rw [indicator_of_notMem hx, map_zero]

theorem shellDoubleCommutator_selfAdjoint (Ω : Opens (Point d)) (t : ℝ) :
    IsSelfAdjoint (shellDoubleCommutator Ω t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', shellDoubleCommutator, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (double_operator_commutator_selfAdjoint
    (shellMomentumMultiplier_selfAdjoint t i) (positionProjection_selfAdjoint Ω)).adjoint_eq

theorem weightedShellDoubleCommutator_selfAdjoint (Ω : Opens (Point d))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsSelfAdjoint
      (weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) := by
  exact (shellDoubleCommutator_selfAdjoint Ω t).conjugate_self
    (shellProfileMultiplier_selfAdjoint h hk t)

theorem channelRootDoubleCommutator_selfAdjoint (Ω : Opens (Point d))
    (b : PositionChannel) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsSelfAdjoint (channelRootDoubleCommutator Ω b h hk t) := by
  cases b with
  | inside => exact weightedShellDoubleCommutator_selfAdjoint Ω h hk t
  | outside =>
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    change (-weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t).adjoint =
      -weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t
    rw [map_neg, (weightedShellDoubleCommutator_selfAdjoint Ω h hk t).adjoint_eq]

theorem wholeSpaceNumerator_selfAdjoint (Ω : Opens (Point d))
    (b : PositionChannel) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsSelfAdjoint (wholeSpaceNumerator Ω b h hk t) := by
  have hm (A B : FreeL2 d →L[ℂ] FreeL2 d) :
      (A * B).adjoint = B.adjoint * A.adjoint :=
    ContinuousLinearMap.adjoint_comp A B
  rw [ContinuousLinearMap.isSelfAdjoint_iff', wholeSpaceNumerator]
  simp only [map_add, map_sub, hm,
    (channelProjection_selfAdjoint Ω b).adjoint_eq,
    (edgeShellMultiplier_selfAdjoint h hk t .root).adjoint_eq,
    (edgeShellMultiplier_selfAdjoint h hk t .xroot).adjoint_eq,
    (edgeShellMultiplier_selfAdjoint h hk t .square).adjoint_eq,
    (channelRootDoubleCommutator_selfAdjoint Ω b h hk t).adjoint_eq, mul_assoc]
  abel

end HighDimensionalNeumannPolya
