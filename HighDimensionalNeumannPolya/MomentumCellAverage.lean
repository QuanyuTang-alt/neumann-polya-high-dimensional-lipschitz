module

public import HighDimensionalNeumannPolya.ParameterSlice
public import HighDimensionalNeumannPolya.PairStripBudget

/-! Quantitative spectral averaging on a single pair of momentum cells. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace ContDiff
namespace HighDimensionalNeumannPolya

def cellDensityConstant (n : ℕ) := (equalWidthDensity_strip_cost (Fin n)).choose

theorem cellDensityConstant_pos (n : ℕ) : 0 < cellDensityConstant n :=
  (equalWidthDensity_strip_cost (Fin n)).choose_spec.1

variable {d n : ℕ} {ι ι' H G K J : Type} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

namespace ParameterSlice

def cellCost (s : ParameterSlice d n) (q : ℕ) (x : ParameterSpace n) (h : ℝ) : ℝ :=
  cellDensityConstant n * s.δ⁻¹^(n+3) * volume.real (closedCoordinateCell x h) *
    (s.t*s.scale)⁻¹^q * h⁻¹^(2*q)

theorem cellCost_nonneg (s : ParameterSlice d n) (q : ℕ) (x : ParameterSpace n)
    {h : ℝ} (hp : 0 < h) : 0 ≤ s.cellCost q x h := by
  unfold cellCost
  have := cellDensityConstant_pos n
  have := s.hδ
  have := s.ht
  have := s.scale_pos
  have := measureReal_nonneg (μ := volume) (s := closedCoordinateCell x h)
  positivity

theorem density_cost (s : ParameterSlice d n) (q : ℕ) (x : ParameterSpace n)
    {h : ℝ} (hp : 0 < h) (hh : h ≤ 1) {v : ParameterSpace n} (hv : ‖v‖ = 1) :
    parameterDirectionalDensityCost volume (fun y => (s.localDensity x h y : ℂ))
      v (s.t*h) (s.scale*h) q ≤ s.cellCost q x h := by
  have he := (equalWidthDensity_strip_cost (Fin n)).choose_spec.2 s.δ s.hδ s.hδ' x v hv.le
    h s.scale s.t (s.t*h) hp hh s.scale_pos s.scale_le s.ht le_rfl q
  unfold cellCost
  rw [show n+3 = Fintype.card (Fin n)+3 by simp]
  exact he

def CellSigns (s : ParameterSlice d n) (D : FrozenBlock d ι H) (E : FrozenBlock d ι' G)
    (x : ParameterSpace n) (h : ℝ) : Prop :=
  ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → ∃ v : ParameterSpace n, ‖v‖ = 1 ∧
    ∀ z ∈ closedCoordinateCell x h, (∀ i, h < σ * ⟪v, s.project (D.y i) + z⟫_ℝ) ∧
      ∀ j, h < τ * ⟪v, s.project (E.y j) + z⟫_ℝ

variable {s : ParameterSlice d (n+1)} {D : FrozenBlock d ι H} {E : FrozenBlock d ι' G}
  {x : ParameterSpace (n+1)} {h : ℝ}

theorem CellSigns.stripBudget (hs : s.CellSigns D E x h) (hp : 0 < h) (hh : h ≤ 1) :
    PairStripBudget (s.localDensity x h) (s.matrix D) (s.matrix E) (s.t*h) (s.scale*h)
      (s.cellCost 1 x h) (s.cellCost 2 x h) := by
  intro σ τ hσ hτ
  obtain ⟨v,hv,hsign⟩ := hs σ τ hσ hτ
  let Q := openParameterCube (n+1) s.δ ∩
    (cellSignRegion v (s.project ∘ D.y) σ h ∩ cellSignRegion v (s.project ∘ E.y) τ h)
  refine ⟨v,Q,hv,(openParameterCube_open _ _).inter
    ((cellSignRegion_open _ _ _ _).inter (cellSignRegion_open _ _ _ _)),
    (openParameterCube_convex _ _).inter
      ((cellSignRegion_convex _ _ _ _).inter (cellSignRegion_convex _ _ _ _)), ?_,
    s.signed_strip D hv hp hh (fun _ hz => hz.1) (fun _ hz => hz.2.1),
    s.signed_strip E hv hp hh (fun _ hz => hz.1) (fun _ hz => hz.2.2),
    s.density_cost 1 x hp hh hv, s.density_cost 2 x hp hh hv⟩
  intro z hz
  have hz' := cellMajorant_in_cube s.hδ x hp hz
  exact ⟨hz'.1, hsign z hz'.2⟩

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ G]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

theorem CellSigns.cap_bound (hs : s.CellSigns D E x h) (hp : 0 < h) (hh : h ≤ 1)
    (C : K →L[ℂ] H) (F : J →L[ℂ] G) {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    (∫ p, s.localDensity x h p * capNorm ((compressedResolvent (s.matrix D p) C).comp
      (U.comp (compressedResolvent (s.matrix E p) F)))) ≤
      8 * T⁻¹ * (singleStripConstant * s.cellCost 1 x h *
        (hilbertSchmidtNorm C ^ 2 + hilbertSchmidtNorm F ^ 2)) +
      64 * T ^ 4 * (pairStripConstant * s.cellCost 2 x h *
        hilbertSchmidtNorm (columnInteraction C U F) ^ 2) :=
  (hs.stripBudget hp hh).cap_bound (coordinateCellDensityMajorant_smooth s.density_smooth _ _)
    (coordinateCellDensityMajorant_compact _ _ hp)
    (fun p => coordinateCellDensityMajorant_nonneg s.density_nonneg _ p _)
    (s.matrix_continuous D).measurable (s.matrix_self D) C
    (s.matrix_continuous E).measurable (s.matrix_self E) F hu
    (mul_pos s.ht hp) (mul_pos s.scale_pos hp)
    ((mul_le_of_le_one_right s.scale_pos.le hh).trans s.scale_le) hT

end ParameterSlice
end HighDimensionalNeumannPolya
