module

public import HighDimensionalNeumannPolya.SharpDoubleHeatTrace
public import HighDimensionalNeumannPolya.SharpVarianceEntries

/-!
Heat bounds for the weighted off-diagonal block and the difference between
the full numerator and C². The former also bounds the first spectral moment
of the variance.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sharpEdgeConstant : ℝ :=
  weightedEdgeHeatConstant (edgeProfileConstant 1 .square) (edgeProfileDegree .square) 1 *
    Real.exp 1

theorem sharpEdgeConstant_nonneg : 0 ≤ sharpEdgeConstant :=
  mul_nonneg (weightedEdgeHeatConstant_nonneg _ _ _) (Real.exp_pos _).le

def sharpDefectConstant : ℝ :=
  2 * (2 * (5 * sharpEdgeConstant + 5 * sharpEdgeConstant) +
    midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2)

theorem sharpDefectConstant_nonneg : 0 ≤ sharpDefectConstant := by
  have h := sharpEdgeConstant_nonneg
  have hm := midpointConstant_pos 2
  have hn := midpointHeatConstant_pos 2
  unfold sharpDefectConstant
  positivity

theorem sharpX_commutator_root_heat (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    hilbertSchmidtSq ((sharpX d * positionProjection Ω - positionProjection Ω * sharpX d)
      * sharpK d) ≤ ENNReal.ofReal (sharpEdgeConstant * relativeHeatMass Ω hfinite) := by
  rw [sharpX_eq_square]
  have h := shellRightFactorCommutator_heat_le Ω hfinite hpos
    (sharpRoot_edgeBounds.profiles .square) sharpRoot_edgeBounds
    (by unfold edgeProfile; fun_prop) Real.continuous_sqrt.measurable hd le_rfl zero_le_one
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [relativeHeatMass, sharpEdgeConstant]
  norm_num
  ring

theorem sharp_off_diagonal_heat (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    hilbertSchmidtSq (positionComplement Ω * sharpX d * positionProjection Ω * sharpK d) ≤
      ENNReal.ofReal (sharpEdgeConstant * relativeHeatMass Ω hfinite) := by
  let T := (sharpX d * positionProjection Ω - positionProjection Ω * sharpX d) * sharpK d
  have he : positionComplement Ω * sharpX d * positionProjection Ω * sharpK d =
      positionComplement Ω * T := by
    unfold T
    rw [← mul_assoc (positionComplement Ω), mul_sub, ← mul_assoc (positionComplement Ω),
      ← mul_assoc (positionComplement Ω) (positionProjection Ω), positionComplement_mul_projection,
      zero_mul, sub_zero]
  have hn : ‖positionComplement Ω‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun f => by simpa only [one_mul] using norm_positionComplement_apply_le Ω f)
  have hs : ENNReal.ofReal (‖positionComplement Ω‖ ^ 2) ≤ 1 := by
    simpa only [one_pow, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  rw [he]
  exact (hilbertSchmidtSq_comp_le _ T).trans
    (((mul_le_mul_left hs _).trans_eq (one_mul _)).trans
      (sharpX_commutator_root_heat Ω hfinite hpos hd))

theorem sharpXC_heat (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    hilbertSchmidtSq ((sharpX d - sharpC Ω) * sharpC Ω) ≤
      ENNReal.ofReal (5 * sharpEdgeConstant * relativeHeatMass Ω hfinite) := by
  have he : (sharpX d - sharpC Ω) * sharpC Ω =
      sharpK d * (((sharpX d * positionProjection Ω - positionProjection Ω * sharpX d) *
        positionProjection Ω) * sharpK d) := by
    rw [sub_mul, sub_mul, mul_assoc (sharpX d) (positionProjection Ω) (positionProjection Ω),
      positionProjection_idempotent, sharpC, sharpX_eq_mul]
    simp only [sub_mul, mul_sub, mul_assoc]
  rw [he, sharpX_eq_square]
  have h := rootProjectedCommutator_heat_le Ω hfinite hpos sharpRoot_edgeBounds
    (sharpRoot_edgeBounds.profiles .square) Real.continuous_sqrt.measurable
    (by unfold edgeProfile; fun_prop) sharpRoot_abs_le_sqrt hd le_rfl zero_le_one
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [relativeHeatMass, sharpEdgeConstant]
  ring

theorem sharpCX_heat (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    hilbertSchmidtSq (sharpC Ω * (sharpX d - sharpC Ω)) ≤
      ENNReal.ofReal (5 * sharpEdgeConstant * relativeHeatMass Ω hfinite) := by
  rw [← hilbertSchmidtSq_adjoint, sharp_adjoint_mul,
    (sharpX_sub_sharpC_positive Ω).isSymmetric.clm_adjoint_eq,
    (sharpC_positive Ω).isSymmetric.clm_adjoint_eq]
  exact sharpXC_heat Ω hfinite hpos hd

theorem sharpZ_sub_square_heat (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    hilbertSchmidtSq (sharpZ Ω - sharpC Ω * sharpC Ω) ≤
      ENNReal.ofReal (sharpDefectConstant * relativeHeatMass Ω hfinite) := by
  have he : sharpZ Ω - sharpC Ω * sharpC Ω =
      ((sharpX d - sharpC Ω) * sharpC Ω + sharpC Ω * (sharpX d - sharpC Ω)) +
        sharpRootDoubleCommutator Ω 0 := by
    rw [sharpZ_eq, momentumDouble_sharpC, mul_sub, sub_mul]
    abel
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hC := sharpEdgeConstant_nonneg
  have h₁ := sharpXC_heat Ω hfinite hpos hd
  have h₂ := sharpCX_heat Ω hfinite hpos hd
  have h₃ := sharpRootDoubleCommutator_heat_le Ω hfinite hpos hd le_rfl zero_le_one
  rw [he]
  refine (hilbertSchmidtSq_add_le _ _).trans
    ((mul_le_mul_right (add_le_add ((hilbertSchmidtSq_add_le _ _).trans
      (mul_le_mul_right (add_le_add h₁ h₂) 2)) h₃) 2).trans_eq ?_)
  have h₀ : 0 ≤ 5 * sharpEdgeConstant * relativeHeatMass Ω hfinite := by positivity
  have htwo (x : ℝ) : 2 * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← ENNReal.ofReal_add h₀ h₀, htwo]
  have hD := midpointConstant_pos 2
  have hN := midpointHeatConstant_pos 2
  rw [show midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2 *
      domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        normalizedHeatLoss Ω hfinite (1 / 4) =
        midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2 * relativeHeatMass Ω hfinite by
          unfold relativeHeatMass; ring,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      htwo]
  exact congrArg ENNReal.ofReal (by unfold sharpDefectConstant; ring)

end HighDimensionalNeumannPolya
