module

public import HighDimensionalNeumannPolya.GridBracketFourier
public import HighDimensionalNeumannPolya.GridPositionSlope
public import HighDimensionalNeumannPolya.GridFarBound

/-! Actual directional costs on sampled plateau matrices. The angular
case depends only on the energy of one coordinate. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis ι ℂ H) (ξ : ι → Point d) (F G : ι → ℝ)

def axisEnergy (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞) (j : Fin d) :=
  heatDirectionEnergy (domainIndicator Ω hf) (1/4) (EuclideanSpace.basisFun (Fin d) ℝ j)

def axisPrice (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞) (r : ℝ) (j : Fin d) :=
  16 * r * surfaceVolume Ω hf + 8 * r⁻¹ * axisEnergy Ω hf j

variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞) {r : ℝ}

theorem axisEnergy_nonneg (j : Fin d) : 0 ≤ axisEnergy Ω hf j := heatDirection_nonneg _ _ _

theorem axisEnergy_sum : ∑ j, axisEnergy Ω hf j ≤ 4 * surfaceVolume Ω hf := by
  have h := surfaceVolume_gradient (by norm_num : (0:ℝ≥0) < 1/4) le_rfl Ω hf
    (EuclideanSpace.basisFun (Fin d) ℝ)
  norm_num [axisEnergy] at h ⊢
  exact h

theorem axisPrice_sum (hr : 0 < r) :
    ∑ j, axisPrice Ω hf r j ≤ (16*d*r + 32*r⁻¹)*surfaceVolume Ω hf := by
  simp only [axisPrice,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (axisEnergy_sum Ω hf) (inv_pos.mpr hr).le]

theorem gridPlateau_axis (hr : 0 < r) (j : Fin d) :
    traceNorm (gridBracket b (gridPosition b ξ F G (plateauIndicator Ω (1/4)))
      (gridAxis (physicalMomentum ∘ ξ) j)) ≤
      axisPrice Ω hf r j * gridMassNorm F * gridMassNorm G := by
  simpa only [EuclideanSpace.basisFun_inner,axisPrice,axisEnergy,gridAxis,Function.comp_apply]
    using! gridPlateau_bracket b ξ F G Ω hf (by norm_num : (0:ℝ≥0) < 1/4) le_rfl
      ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one j) hr

omit [CompleteSpace H] in
theorem gridBracket_negative_trace (A : H →L[ℂ] H) (a : ι → ℝ) :
    traceNorm (gridBracket b A (fun i => -a i)) = traceNorm (gridBracket b A a) := by
  have he : basisDiag b (fun i => -a i) = -basisDiag b a := by
    apply basis_ext b
    intro i
    simp
  have hd : gridBracket b A (fun i => -a i) = -gridBracket b A a := by
    rw [gridBracket,he,neg_mul,mul_neg,gridBracket]
    abel
  rw [hd,traceNorm_neg (isTraceClass_of_finiteDimensional_domain _)]

def rotationTraceConstant : ℝ := (2*Real.pi)⁻¹ * primaryRotationFourierBound

theorem rotationTraceConstant_nonneg : 0 ≤ rotationTraceConstant := by
  unfold rotationTraceConstant
  positivity

theorem gridBracket_factor_trace (y : ι → Point d) (A : H →L[ℂ] H)
    (q : PrimaryRotationFactor d) :
    traceNorm (gridBracket b A (primaryRotationFactorValue q ∘ y)) ≤
      rotationTraceConstant * traceNorm (gridBracket b A (gridAxis y q.1.1)) := by
  have h := gridBracket_rotation b A (signedPrimaryCoordinate q.1 ∘ y) q.2
  change _ ≤ rotationTraceConstant * traceNorm (gridBracket b A (signedPrimaryCoordinate q.1 ∘ y)) at h
  apply h.trans
  by_cases hq : q.1.2
  · simp only [Function.comp_def,signedPrimaryCoordinate,hq,↓reduceIte]
    exact le_rfl
  · simp only [Function.comp_def,signedPrimaryCoordinate,ite_eq_right hq]
    rw [gridBracket_negative_trace b A (fun i => y i q.1.1)]
    exact le_rfl

end HighDimensionalNeumannPolya
