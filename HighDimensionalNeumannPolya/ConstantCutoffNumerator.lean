module

public import HighDimensionalNeumannPolya.OriginalCutoffRealCount
public import HighDimensionalNeumannPolya.WholeSpaceCutoffCount

/-! The spatially constant test gives exactly the numerator used for
the angular trial. The same sandwich identity permits general cutoffs. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal
namespace HighDimensionalNeumannPolya

open ComplexNeumann
open NeumannProduct (Point)

variable {d : ℕ} (Ω : Opens (Point d))

theorem constantCutoff_admissible : SpatialCutoffAdmissible Ω 0 0 (fun _ => 1) := by
  refine ⟨contDiff_const, fun _ => zero_le_one, fun _ => le_rfl, ?_, ?_⟩
  · intro x
    simp [gradient_fun_const]
  · simp [spatialCutoffDefect]

theorem fourierConjugateSymbol_eq_zero (m : BoundedSymbol (Point d))
    (hz : ∀ x, m.symbol x = 0) : fourierConjugateSymbol m = 0 := by
  have hm : m.operator volume = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [m.operator_coeFn volume f, Lp.coeFn_zero ℂ 2 (volume (α := Point d))] with x hx h
    change m.operator volume f x = (0 : FreeL2 d) x
    rw [hx, hz, zero_mul, h]
    rfl
  simp [fourierConjugateSymbol, hm]

theorem constantCutoff_position :
    spatialCutoffPositionOperator (constantCutoff_admissible Ω) = positionProjection Ω := by
  have h : (spatialCutoffPositionSymbol (constantCutoff_admissible Ω)).operator volume =
      (positionSymbol Ω).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro x
    simp [spatialCutoffPositionSymbol, positionSymbol]
  unfold spatialCutoffPositionOperator fourierConjugateSymbol positionProjection positionMultiplier
  rw [h]

theorem constantCutoff_gradient (t : ℝ) :
    spatialCutoffGradientOperator (constantCutoff_admissible Ω) le_rfl t = 0 := by
  have h₀ : spatialCutoffQ0Operator (constantCutoff_admissible Ω) le_rfl = 0 := by
    apply fourierConjugateSymbol_eq_zero
    intro x
    simp [spatialCutoffQ0Symbol, spatialCutoffQ0, gradient_fun_const]
  have h₁ (i : Fin d) : spatialCutoffQ1Operator (constantCutoff_admissible Ω) le_rfl i = 0 := by
    apply fourierConjugateSymbol_eq_zero
    intro x
    simp [spatialCutoffQ1Symbol, spatialCutoffQ1, gradient_fun_const]
  simp [spatialCutoffGradientOperator, h₀, h₁, multiplierCommutator]

theorem constantCutoff_numerator (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    originalCutoffNumerator (constantCutoff_admissible Ω) le_rfl ε ha ht =
      originalSignedNumerator Ω ε ha ht := by
  simp only [originalCutoffNumerator, originalCutoffDisplacement,
    originalCutoffGradientSandwich, constantCutoff_position, constantCutoff_gradient,
    mul_zero, zero_mul, smul_zero, add_zero]
  rfl

theorem coefficient_frozenInverse (ε : ℝ≥0) (R : ℝ≥0) (p : ℝ) {t l : ℝ}
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    coefficientSymbolMultiplier R (frozenInverseBoundedSymbol ε p t l ht hl r hr) =
      inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r) := by
  rw [sourceInverseDenominatorWeight_operator ε R p t l ht hl r hr]
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  apply (coefficientSymbolMultiplier_coeFn R _ u).trans
  refine Filter.EventuallyEq.trans ?_
    ((sourceInverseDenominatorWeight ε R p t l ht hl r hr).operator_coeFn u).symm
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [sourceInverseDenominatorWeight_symbol]
    rfl

end HighDimensionalNeumannPolya
