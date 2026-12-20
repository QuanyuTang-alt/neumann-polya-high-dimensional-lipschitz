module

public import HighDimensionalNeumannPolya.OriginalCutoffQuadraticEndpoints
public import HighDimensionalNeumannPolya.SpatialCutoffGramIdentification
public import HighDimensionalNeumannPolya.ShellCoefficientAlgebra

/-!
The original signed endpoints and enlarged shell momenta on the actual
coefficient Hilbert space. The spatial derivative correction commutes
with inserting the real root weight in the precise sandwich sense.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya.FrozenTrial

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K] {d : ℕ}

theorem cutoffGradientCorrection_composition (F : H →L[ℂ] K)
    (Q : Fin d → H →L[ℂ] K) (X : Fin d → H →L[ℂ] H)
    (W : H →L[ℂ] H) (hW : IsSelfAdjoint W) (hc : ∀ i, Commute W (X i)) :
    cutoffGradientCorrection (F.comp W) (fun i => (Q i).comp W) X =
      W * cutoffGradientCorrection F Q X * W := by
  have hcross (i : Fin d) :
      (F.comp W).adjoint.comp ((Q i).comp W) =
        W * (F.adjoint.comp (Q i)) * W := by
    simp only [ContinuousLinearMap.adjoint_comp, hW.isSymmetric.clm_adjoint_eq,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hcomm (i : Fin d) (A : H →L[ℂ] H) :
      X i * (W * A * W) - (W * A * W) * X i =
        W * (X i * A - A * X i) * W := by
    calc
      _ = (X i * W) * A * W - W * A * (W * X i) := by noncomm_ring
      _ = (W * X i) * A * W - W * A * (X i * W) := by rw [(hc i).eq]
      _ = _ := by noncomm_ring
  simp only [cutoffGradientCorrection, gram_composition _ W hW, hcross, hcomm,
    Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc]

end HighDimensionalNeumannPolya.FrozenTrial

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem double_commutator_polynomial {A : Type*} [Ring A] (X P : A) :
    X * (X * P - P * X) - (X * P - P * X) * X =
      X * X * P + P * (X * X) - (X * P * X + X * P * X) := by
  noncomm_ring

theorem frequencyCompression_fintype_sum (R : ℝ≥0) {ι : Type*} [Fintype ι]
    (A : ι → FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (∑ i, A i) = ∑ i, frequencyCompression R (A i) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [frequencyCompression, ContinuousLinearMap.comp_apply, sum_apply, map_sum]

theorem frequencyCompression_sandwich_mul (R : ℝ≥0)
    (l r : BoundedSymbol (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (l.operator volume * A * r.operator volume) =
      coefficientSymbolMultiplier R l * frequencyCompression R A *
        coefficientSymbolMultiplier R r := by
  rw [mul_assoc, mul_assoc (coefficientSymbolMultiplier R l)]
  exact frequencyCompression_sandwich R l r A

theorem originalSignedProductSymbol_frequency_supported (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (m n : ℕ) (ξ : Point d)
    (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
    (originalSignedProductSymbol ε ha ht m n).symbol ξ = 0 :=
  originalSignedProductSymbol_frozenSupported ε ha ht m n ξ
    (frozenXSymbol_neg_outside ε _ t ξ hξ)

theorem coefficient_originalSignedRoot (R : ℝ≥0) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    coefficientSymbolMultiplier (d := d) R (originalSignedProductSymbol ε ha ht 0 0) =
      (cutoffRootWeight ε ((d : ℝ) / 2) t a R).operator := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coefficientSymbolMultiplier_coeFn R
    (originalSignedProductSymbol ε ha ht 0 0) u,
    (cutoffRootWeight ε ((d : ℝ) / 2) t a R).operator_coeFn u] with ξ h₁ h₂
  rw [h₁, h₂, originalSignedProductSymbol_symbol]
  simp only [pow_zero, Nat.zero_add, pow_one, one_mul, cutoffRootWeight, frozenRootSymbol]

theorem coefficient_originalSignedXRoot (R : ℝ≥0) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    coefficientSymbolMultiplier (d := d) R (originalSignedProductSymbol ε ha ht 1 0) =
      FrozenTrial.radialX (momentum R) (regularizationWeight ε R).operator
        ((d : ℝ) / 2) t * (cutoffRootWeight ε ((d : ℝ) / 2) t a R).operator := by
  let W := cutoffRootWeight (d := d) ε ((d : ℝ) / 2) t a R
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coefficientSymbolMultiplier_coeFn R
    (originalSignedProductSymbol ε ha ht 1 0) u,
    radialX_coeFn R (regularizationWeight ε R) ((d : ℝ) / 2) t (W.operator u),
    W.operator_coeFn u] with ξ h₁ h₂ h₃
  change _ = (FrozenTrial.radialX (momentum R) (regularizationWeight ε R).operator
    ((d : ℝ) / 2) t (W.operator u)).val ξ
  rw [h₁, h₂, h₃, originalSignedProductSymbol_symbol]
  simp only [pow_one, Nat.zero_add, W, cutoffRootWeight, frozenRootSymbol,
    frozenXSymbol, regularizationWeight, Complex.ofReal_mul, mul_assoc]

theorem coefficient_originalSignedSquare (R : ℝ≥0) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    coefficientSymbolMultiplier (d := d) R (originalSignedProductSymbol ε ha ht 0 1) =
      (cutoffRootWeight ε ((d : ℝ) / 2) t a R).operator *
        (cutoffRootWeight ε ((d : ℝ) / 2) t a R).operator := by
  let W := cutoffRootWeight (d := d) ε ((d : ℝ) / 2) t a R
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coefficientSymbolMultiplier_coeFn R
    (originalSignedProductSymbol ε ha ht 0 1) u,
    W.operator_coeFn (W.operator u), W.operator_coeFn u] with ξ h₁ h₂ h₃
  change _ = (W.operator (W.operator u)).val ξ
  rw [h₁, h₂, h₃, originalSignedProductSymbol_symbol]
  simp only [pow_zero, one_mul, W, cutoffRootWeight, frozenRootSymbol]
  norm_num
  ring

theorem coefficient_supportedShellMomentum (ε : ℝ≥0) (t : ℝ) (i : Fin d) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    coefficientSymbolMultiplier R
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i) = momentum R i := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coefficientSymbolMultiplier_coeFn R
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i) u,
    momentum_coeFn R i u, frequencySpace_hasSupport u] with ξ h₁ h₂ hu
  rw [h₁, h₂]
  by_cases hξ : ‖ξ‖ ≤ R
  · have hm := mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2 * Real.pi)
    rw [← norm_physicalMomentum] at hm
    have hs := pow_le_pow_left₀ (norm_nonneg (physicalMomentum ξ)) hm 2
    have hx : 0 < shellX d (supportedMomentumShellTime (d := d) ε t) ξ := by
      unfold shellX supportedMomentumShellTime
      change 0 < (d : ℝ) / 2 + ((2 * Real.pi * R) ^ 2 + 1 - (d : ℝ) / 2) -
        ‖physicalMomentum ξ‖ ^ 2
      linarith only [hs]
    rw [shellMomentumSymbol_of_pos _ _ ξ hx]
    rfl
  · rw [hu (lt_of_not_ge hξ), mul_zero, mul_zero]

theorem frequencyCompression_supportedMomentumDoubleCommutator
    (ε : ℝ≥0) (t : ℝ) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    frequencyCompression R
      (momentumDoubleCommutator (supportedMomentumShellTime (d := d) ε t) A) =
        FrozenTrial.doubleCommutator (frequencyCompression R A) (momentum R) := by
  simp only [momentumDoubleCommutator, frequencyCompression_fintype_sum,
    frequencyCompression_commutator, coefficient_supportedShellMomentum,
    ← ContinuousLinearMap.mul_def, FrozenTrial.doubleCommutator]
  apply Finset.sum_congr rfl
  intro i _
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  let X := momentum R i
  let P := frequencyCompression R A
  change X * (X * P - P * X) - (X * P - P * X) * X =
    X * X * P + P * (X * X) - (2 : ℂ) • (X * P * X)
  have htwo (T : frequencySpace (d := d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t) →L[ℂ]
      frequencySpace (d := d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t)) :
      (2 : ℂ) • T = T + T := by module
  rw [htwo]
  exact double_commutator_polynomial X P

end HighDimensionalNeumannPolya
