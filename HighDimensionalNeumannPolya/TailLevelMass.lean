module

public import HighDimensionalNeumannPolya.TailHeatNorm
public import HighDimensionalNeumannPolya.TailHeatSet

/-! On a superlevel set the local heat integral is paid for by
the filtered Hilbert--Schmidt mass. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
namespace NormalizedDomain
variable (X : NormalizedDomain) {q : ℝ} (hq : 0 < q)
open TailHeat
variable {b : ℝ≥0} {β : ℝ} {S : Opens (Point X.d)}

theorem weighted_heat_lower (hd : 4 ≤ X.d) (b : ℝ≥0)
    (hl : ∀ x ∈ (S : Set (Point X.d)), β ≤ X.gamma hq x) :
    unitWeyl X.d * (β * parcel X.Ω.domain S b) ≤
      hilbertSchmidtNorm (X.F hq * sharpK X.d * (heat X.Ω.domain b * positionProjection S)) ^ 2 := by
  let a := boundedSymbolMul (heatPositionSymbol X.Ω.domain b) (positionSymbol S)
  have he (x : Point X.d) : a.symbol x =
      (S : Set (Point X.d)).indicator (heatPositionIndicator X.Ω.domain b) x := by
    by_cases h : x ∈ (S : Set (Point X.d)) <;>
      simp [a,boundedSymbolMul,positionSymbol,heatPositionSymbol,h]
  have hi : MemLp a.symbol 2 volume := by
    rw [funext he]
    exact (memLp_heatPositionIndicator X.Ω.domain X.Ω.volume_lt_top b).indicator
      S.isOpen.measurableSet.nullMeasurableSet
  have hr (x : Point X.d) : (starRingEnd ℂ) (a.symbol x) = a.symbol x := by
    rw [he]
    by_cases h : x ∈ (S : Set (Point X.d)) <;> simp [h,conj_heatPositionIndicator]
  have ha : heat X.Ω.domain b * positionProjection S = fourierConjugateSymbol a :=
    spatial_symbol_mul _ _
  rw [ha,(X.gamma_hs hq a hi hr hd).2,parcel,← integral_indicator S.isOpen.measurableSet,
    ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (unitWeyl_pos X.dim_pos).le
  apply integral_mono (((parcel_int X.Ω.volume_lt_top b).indicator
    S.isOpen.measurableSet).const_mul β) (X.weighted_gamma hq a hd hi)
  intro x
  dsimp only
  rw [he]
  by_cases h : x ∈ (S : Set (Point X.d))
  · rw [indicator_of_mem h,indicator_of_mem h,mul_comm]
    exact mul_le_mul_of_nonneg_left (hl x h) (sq_nonneg _)
  simp [h]

theorem superlevel_mass (hd : 4 ≤ X.d) (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) ≤ 1) (β : ℝ) :
    β * parcel X.Ω.domain (X.level (X.density hq hd) β) b ≤
      2*q*cost b * X.levelVol (X.density hq hd) β + 2*price*b*X.surface := by
  apply (mul_le_mul_iff_right₀ (unitWeyl_pos X.dim_pos)).mp
  refine (X.weighted_heat_lower hq (S:=X.level (X.density hq hd) β) hd b
    (fun x hx => (show β < X.gamma hq x from hx.2).le)).trans ?_
  refine (X.heat_local hq hb hb' hd (X.level_fin _ _)).trans_eq ?_
  rw [X.B_surface,levelVol]
  ring

end NormalizedDomain
end HighDimensionalNeumannPolya
