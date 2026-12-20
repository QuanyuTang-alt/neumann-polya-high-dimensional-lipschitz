module

public import HighDimensionalNeumannPolya.GridLinkLevelBound
public import HighDimensionalNeumannPolya.GridLinkExpansion
public import HighDimensionalNeumannPolya.GridScaleIntegration

/-! The active-active estimate. No independence of the two free
inverses is needed. The gap loss occurs only in the second term,
where it can be absorbed by the initial Hilbert--Schmidt accuracy. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι ι' K J : Type} [Countable ι] [Countable ι']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

theorem FreePacket.active_pair_average (D : FreePacket d ι K) (E : FreePacket d ι' J)
    (s : ParameterSlice d 24) {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1)
    (S : Finset ι) (T : Finset ι') {b L : ℝ} (hb : 0 < b) (hL : 4 ≤ L)
    (hy : ∀ i ∈ S, ‖D.projected s i‖ + 7 ≤ L)
    (hz : ∀ j ∈ T, ‖E.projected s j‖ + 7 ≤ L)
    (k : Fin 24) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, ⟪D.F i,U (E.F j)⟫_ℂ ≠ 0 →
      g ≤ |(D.projected s i - E.projected s j) k|) :
    (∫ x, capNorm (D.link E s U S T x) ∂s.law) ≤
      gridScaleTotal * s.comparisonCost b L g (D.mass S + E.mass T) (D.linkMass E U S T) :=
  integral_le_gridScaleTotal (D.law_integrable E s U S T) (fun _ => capNorm_nonneg _)
    (D.levelCharge_integrable E s U S T) (D.levelCharge_nonneg E s U S T)
    (D.capNorm_le_levelCharges E s U S T k hg hgap)
    (s.comparisonCost_nonneg hb hL hg (add_nonneg (D.mass_nonneg S) (E.mass_nonneg T))
      (D.linkMass_nonneg E U S T))
    (fun e => D.grid_charge_bound E s S T e hu hb hL hy hz k hg hgap)

end HighDimensionalNeumannPolya
