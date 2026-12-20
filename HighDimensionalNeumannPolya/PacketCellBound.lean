module

public import HighDimensionalNeumannPolya.PacketLink
public import HighDimensionalNeumannPolya.ActiveParameterGrid

/-! Returning from a smooth majorant to the half-open parameter cell. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι ι' K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

namespace ParameterSlice

def cellFactor (s : ParameterSlice d 24) (q : ℕ) :=
  cellDensityConstant 24 * s.δ⁻¹ ^ 27 * (s.t * s.scale)⁻¹ ^ q * gridStep⁻¹ ^ (2*q)

theorem cellFactor_pos (s : ParameterSlice d 24) (q : ℕ) : 0 < s.cellFactor q := by
  unfold cellFactor
  have h₁ := cellDensityConstant_pos 24
  have h₂ := s.hδ
  have h₃ := s.ht
  have h₄ := s.scale_pos
  have h₅ := gridStep_pos
  positivity

theorem grid_cost (s : ParameterSlice d 24) (q l : ℕ) (j : NoiseIndex) :
    s.cellCost q (gridCenter l j) (gridRadius l) =
      s.cellFactor q * gridMass l j * (dyadicScale l)⁻¹^(2*q) := by
  unfold cellFactor cellCost gridRadius gridMass doubledDyadicGridCell gridCenter dyadicGridWidth
  rw [mul_inv, mul_pow]
  ring

theorem localDensity_eq (s : ParameterSlice d 24) (l : ℕ) (j : NoiseIndex)
    {x : NoiseSpace} (hx : x ∈ gridCube l j) :
    s.localDensity (gridCenter l j) (gridRadius l) x = s.density x :=
  coordinateCellDensityMajorant_eq_on_half_cell _ _ _ (gridRadius_pos l)
    (halfOpenCoordinateCell_subset_closed _ _ hx)

theorem localDensity_integrable (s : ParameterSlice d 24) (l : ℕ) (j : NoiseIndex) :
    Integrable (s.localDensity (gridCenter l j) (gridRadius l)) :=
  (coordinateCellDensityMajorant_smooth s.density_smooth _ _).continuous.integrable_of_hasCompactSupport
    (coordinateCellDensityMajorant_compact _ _ (gridRadius_pos _))

theorem integral_cube_le (s : ParameterSlice d 24) (l : ℕ) (j : NoiseIndex)
    {f : NoiseSpace → ℝ} (hp : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => s.localDensity (gridCenter l j) (gridRadius l) x * f x)) :
    (∫ x in gridCube l j, f x ∂s.law) ≤
      ∫ x, s.localDensity (gridCenter l j) (gridRadius l) x * f x := by
  rw [← integral_indicator (gridCube_measurable l j), s.law_integral]
  let g := fun x => s.localDensity (gridCenter l j) (gridRadius l) x * f x
  have he : (fun x => s.density x * (gridCube l j).indicator f x) =
      (gridCube l j).indicator g := by
    funext x
    by_cases hx : x ∈ gridCube l j
    · simp only [indicator_of_mem hx,g,s.localDensity_eq l j hx]
    · simp [hx]
  rw [he]
  refine integral_mono (hi.indicator (gridCube_measurable l j)) hi ?_
  intro x
  exact Set.indicator_le_self' (fun _ _ => mul_nonneg
    (coordinateCellDensityMajorant_nonneg s.density_nonneg _ _ _) (hp _)) x

end ParameterSlice

namespace FreePacket
variable (D : FreePacket d ι K) (E : FreePacket d ι' J) (s : ParameterSlice d 24)

theorem link_cell_bound {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1) (S : Finset ι) (T : Finset ι')
    (l : ℕ) (j : NoiseIndex) (hs : s.CellSigns (D.block S) (E.block T)
      (gridCenter l j) (gridRadius l)) {b : ℝ} (hb : 0 < b) :
    (∫ x in gridCube l j, capNorm (D.link E s U S T x) ∂s.law) ≤
      8 * b⁻¹ * (singleStripConstant * (s.cellFactor 1 * gridMass l j * (dyadicScale l)⁻¹^2) *
        (D.mass S + E.mass T)) +
      64 * b^4 * (pairStripConstant * (s.cellFactor 2 * gridMass l j * (dyadicScale l)⁻¹^4) *
        D.linkMass E U S T) := by
  refine (s.integral_cube_le l j (fun _ => capNorm_nonneg _)
    (D.weighted_integrable E s (s.localDensity_integrable _ _) U S T)).trans ?_
  have hh := hs.cap_bound (gridRadius_pos l) (gridRadius_le l) (D.columns S) (E.columns T) hu hb
  rw [s.grid_cost, s.grid_cost, columns_hs, columns_hs, columns_interaction_hs] at hh
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hh
  filter_upwards [D.compressed_ae s S, E.compressed_ae s T] with x h₁ h₂
  rw [h₁,h₂]
  rfl

end FreePacket
end HighDimensionalNeumannPolya
