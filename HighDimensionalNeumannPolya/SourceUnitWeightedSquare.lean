module

public import HighDimensionalNeumannPolya.SourceUnitWeightedCancellation

/-!
The factor F = 1 + f is included in the adjacent actual source
endpoint. The uniform square-column estimate therefore controls
F S P H without using the global operator norm of F.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def SupportedComplexSourceFactor.unitMul {ε : ℝ≥0} {t : ℝ}
    (f a : SupportedComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d where
  factor := {
    value := fun y => (1 + f.factor.value y) * a.factor.value y
    degree := f.factor.degree + a.factor.degree
    bound := 2 * (1 + f.factor.bound) * a.factor.bound
    bound_nonneg := by have hf := f.factor.bound_nonneg; have ha := a.factor.bound_nonneg; positivity
    smooth := (contDiff_const.add f.factor.smooth).mul a.factor.smooth
    control := by
      have h1 := (complexSourcePolynomialControl_one (d := d) ε t).mono_degree
        zero_le_one (Nat.zero_le f.factor.degree)
      have hf := f.factor.smooth.differentiable (by norm_num)
      have ha := a.factor.smooth.differentiable (by norm_num)
      have hplus := h1.add f.factor.control (differentiable_const (1 : ℂ)) hf
      exact hplus.mul ((differentiable_const (1 : ℂ)).add hf) ha
        (by have h := f.factor.bound_nonneg; positivity) a.factor.bound_nonneg a.factor.control }
  source := by
    intro y hy
    change (1 + f.factor.value y) * a.factor.value y = 0
    rw [a.source y hy, mul_zero]

theorem SupportedComplexSourceFactor.unitMul_band {ε : ℝ≥0} {t : ℝ}
    (f a : SupportedComplexSourceFactor ε t d) {s : Finset (Fin d)}
    (ha : ComplexPhysicalBandSupported s a.factor.value) :
    ComplexPhysicalBandSupported s (f.unitMul a).factor.value := by
  intro y hy
  change (1 + f.factor.value y) * a.factor.value y = 0
  rw [ha y hy, mul_zero]

theorem SupportedComplexSourceFactor.unitMul_operator {ε : ℝ≥0} {t : ℝ}
    (f a : SupportedComplexSourceFactor ε t d) :
    (f.unitMul a).symbol.operator volume =
      (1 + f.symbol.operator volume) * a.symbol.operator volume := by
  calc
    _ = (boundedSymbolMul (boundedSymbolAdd boundedSymbolOne f.symbol) a.symbol).operator volume := by
      apply BoundedSymbol.operator_eq_of_symbol_eq
      intro ξ
      rfl
    _ = _ := by rw [boundedSymbolMul_operator, boundedSymbolAdd_operator, boundedSymbolOne_operator]

theorem complexSourcePosition_unitMul_left (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (f a b : SupportedComplexSourceFactor ε t d) :
    complexSourcePositionOperator Ω hτ
      (f.unitMul a).factor.smooth b.factor.smooth (f.unitMul a).source b.source .square =
        (1 + f.symbol.operator volume) *
          complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square := by
  change (f.unitMul a).symbol.operator volume * (_ * b.symbol.operator volume) = _
  rw [f.unitMul_operator]
  simp only [mul_assoc]
  rfl

theorem uniform_complex_source_two_unit_square_column (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a b f v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ N →
              f.factor.degree ≤ N → v.factor.degree ≤ N →
                a.factor.bound ≤ C → b.factor.bound ≤ C →
                  f.factor.bound ≤ C → v.factor.bound ≤ C →
                    ∀ s u w : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value →
                        ComplexPhysicalBandSupported w v.factor.value → ∀ j : ℕ,
                          j ≤ max s.card u.card → j ≤ w.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                            let S := complexSourcePositionOperator Ω hτ
                              a.factor.smooth b.factor.smooth a.source b.source .square
                            let A := (1 + f.symbol.operator volume) * S * positionProjection Ω *
                              (1 + v.symbol.operator volume)
                            IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                              Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                                Real.sqrt (relativeHeatMass Ω hfinite) := by
  let C' := 2 * (1 + C) * C
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCC' : C ≤ C' := by dsimp only [C']; nlinarith only [hC, sq_nonneg C]
  have hC' : 1 ≤ C' := hC.trans hCC'
  obtain ⟨Q, hQ, D, hD, h₀⟩ := uniform_complex_source_unit_column_exponential ε hT hC' (2 * N)
  refine ⟨Q, hQ, D, hD, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a b f v ha hb hf hv haC hbC hfC hvC
    s u w hsa hsb hsv j hj hjw τ hτ
  have hf' : (f.unitMul a).factor.degree ≤ 2 * N := by
    change f.factor.degree + a.factor.degree ≤ 2 * N
    omega
  have hf'C : (f.unitMul a).factor.bound ≤ C' := by
    change 2 * (1 + f.factor.bound) * a.factor.bound ≤ 2 * (1 + C) * C
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfC) (by norm_num))
      haC a.factor.bound_nonneg (by positivity)
  have h := h₀ d hd Ω hfinite hpos t ht htT (f.unitMul a) b v hf' (by omega) (by omega)
    hf'C (hbC.trans hCC') (hvC.trans hCC') s u w (f.unitMul_band a hsa) hsb hsv j hj hjw τ hτ
  dsimp only at h ⊢
  rw [complexSourcePosition_unitMul_left Ω hτ f a b] at h
  exact h

end HighDimensionalNeumannPolya
