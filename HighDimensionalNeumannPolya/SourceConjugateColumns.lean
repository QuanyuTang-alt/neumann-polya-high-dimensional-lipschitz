module

public import HighDimensionalNeumannPolya.SourceColumnFiniteReconstruction

/-!
Conjugating the actual source functions preserves their derivative
controls and angular supports. Taking the adjoint then proves the
reverse square-column estimate, also for the complete unit weight.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fderiv_conj_apply {f : Point d → ℂ} (hf : Differentiable ℝ f)
    (y e : Point d) :
    fderiv ℝ (fun z => (starRingEnd ℂ) (f z)) y e =
      (starRingEnd ℂ) (fderiv ℝ f y e) := by
  have h := Complex.conjCLE.hasFDerivAt.comp y (hf y).hasFDerivAt
  change HasFDerivAt (fun z => (starRingEnd ℂ) (f z)) _ y at h
  rw [h.fderiv]
  rfl

def ComplexSourceFactor.conjugate {ε : ℝ≥0} {t : ℝ}
    (a : ComplexSourceFactor ε t d) : ComplexSourceFactor ε t d where
  value y := (starRingEnd ℂ) (a.value y)
  degree := a.degree
  bound := a.bound
  bound_nonneg := a.bound_nonneg
  smooth := Complex.conjCLE.contDiff.comp a.smooth
  control := by
    intro e he ξ hx
    rw [fderiv_conj_apply (a.smooth.differentiable (by norm_num))]
    simpa only [Complex.norm_conj] using a.control e he ξ hx

def SupportedComplexSourceFactor.conjugate {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d where
  factor := a.factor.conjugate
  source := by
    intro y hy
    change (starRingEnd ℂ) (a.factor.value y) = 0
    rw [a.source y hy, map_zero]

theorem SupportedComplexSourceFactor.conjugate_band {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) {s : Finset (Fin d)}
    (ha : ComplexPhysicalBandSupported s a.factor.value) :
    ComplexPhysicalBandSupported s a.conjugate.factor.value := by
  intro y hy
  change (starRingEnd ℂ) (a.factor.value y) = 0
  rw [ha y hy, map_zero]

theorem SupportedComplexSourceFactor.conjugate_operator {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) :
    a.conjugate.symbol.operator volume = (a.symbol.operator volume).adjoint := by
  rw [BoundedSymbol.adjoint_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rfl

theorem complexSourcePosition_square_adjoint (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d) :
    (complexSourcePositionOperator Ω hτ
      a.factor.smooth b.factor.smooth a.source b.source .square).adjoint =
        complexSourcePositionOperator Ω hτ b.conjugate.factor.smooth
          a.conjugate.factor.smooth b.conjugate.source a.conjugate.source .square := by
  let L := shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε (t + 1))
  have hL : IsSelfAdjoint L := shellDoubleCommutator_selfAdjoint Ω _
  change (a.symbol.operator volume * (L * b.symbol.operator volume)).adjoint =
    b.conjugate.symbol.operator volume * (L * a.conjugate.symbol.operator volume)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    hL.adjoint_eq,
    ← SupportedComplexSourceFactor.conjugate_operator, ContinuousLinearMap.comp_assoc]

theorem uniform_complex_source_reverse_unit_column_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a b v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ N → v.factor.degree ≤ N →
              a.factor.bound ≤ C → b.factor.bound ≤ C → v.factor.bound ≤ C →
                ∀ s u w : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ComplexPhysicalBandSupported u b.factor.value →
                    ComplexPhysicalBandSupported w v.factor.value → ∀ j : ℕ,
                      j ≤ max s.card u.card → j ≤ w.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                        let S := complexSourcePositionOperator Ω hτ
                          a.factor.smooth b.factor.smooth a.source b.source .square
                        IsHilbertSchmidt ((1 + v.symbol.operator volume) * positionProjection Ω * S) ∧
                          hilbertSchmidtNorm
                            ((1 + v.symbol.operator volume) * positionProjection Ω * S) ≤
                              Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                                Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, hD, h₀⟩ := uniform_complex_source_unit_column_exponential ε hT hC N
  refine ⟨Q, hQ, D, hD, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a b v ha hb hv haC hbC hvC
    s u w hsa hsb hsv j hj hjw τ hτ
  have h := h₀ d hd Ω hfinite hpos t ht htT b.conjugate a.conjugate v.conjugate
    hb ha hv hbC haC hvC u s w (b.conjugate_band hsb) (a.conjugate_band hsa)
      (v.conjugate_band hsv) j (by simpa only [max_comm] using hj) hjw τ hτ
  let S := complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square
  let A := complexSourcePositionOperator Ω hτ b.conjugate.factor.smooth
    a.conjugate.factor.smooth b.conjugate.source a.conjugate.source .square
  have he : (A * positionProjection Ω * (1 + v.conjugate.symbol.operator volume)).adjoint =
      (1 + v.symbol.operator volume) * positionProjection Ω * S := by
    rw [show A = S.adjoint from (complexSourcePosition_square_adjoint Ω hτ a b).symm]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, map_add,
      ContinuousLinearMap.adjoint_one,
      v.conjugate_operator, ContinuousLinearMap.adjoint_adjoint,
      (positionProjection_selfAdjoint Ω).adjoint_eq, ContinuousLinearMap.comp_assoc]
  dsimp only at h ⊢
  refine ⟨?_, ?_⟩
  · exact he ▸ h.1.adjoint
  · rw [← he, hilbertSchmidtNorm_adjoint]
    exact h.2

end HighDimensionalNeumannPolya
