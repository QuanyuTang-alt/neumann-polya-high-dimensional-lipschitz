module

public import HighDimensionalNeumannPolya.DiluteBand
public import HighDimensionalNeumannPolya.OriginalCutoffCompression
public import HighDimensionalNeumannPolya.SharpOperators

/-! Indicator of the fixed interior band in the two Fourier models. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)

def mask (d : ℕ) (D : ℝ) : BoundedSymbol (Point d) where
  symbol := (diluteBand d D).indicator (fun _ => (1:ℂ))
  measurable := measurable_const.indicator (measurableSet_diluteBand _ _)
  bound := 1
  norm_le ξ := by
    by_cases h : ξ ∈ diluteBand d D <;> simp [h]

def radius (d : ℕ) := frozenFrequencyRadius 0 ((d:ℝ)/2) 0

def time (d : ℕ) := supportedMomentumShellTime (d:=d) 0 0

def weight (d : ℕ) (D : ℝ) : FrequencyWeight d (radius d) where
  symbol := (diluteBand d D).indicator (fun _ => (1:ℝ))
  measurable := measurable_const.indicator (measurableSet_diluteBand _ _)
  bound := 1
  abs_le ξ _ := by
    by_cases h : ξ ∈ diluteBand d D <;> simp [h]

theorem mask_in {ξ : Point d} (h : ξ ∈ diluteBand d D) : (mask d D).symbol ξ = 1 :=
  indicator_of_mem h (fun _ => (1:ℂ))

theorem mask_out {ξ : Point d} (h : ξ ∉ diluteBand d D) : (mask d D).symbol ξ = 0 :=
  indicator_of_notMem h (fun _ => (1:ℂ))

theorem mask_support (hD : 0 ≤ D) (ξ : Point d) (hx : frozenXSymbol 0 ((d:ℝ)/2) 0 ξ < 0) :
    (mask d D).symbol ξ = 0 := mask_out fun h => hx.not_ge (innerBall_subset hD h.1)

theorem mask_ball (hD : 0 ≤ D) (ξ : Point d) (hx : (radius d:ℝ) < ‖ξ‖) :
    (mask d D).symbol ξ = 0 := mask_support hD ξ (frozenXSymbol_neg_outside _ _ _ _ hx)

theorem mask_mem (d : ℕ) (hD : 0 ≤ D) : MemLp (mask d D).symbol 2 volume :=
  memLp_indicator_const 2 (measurableSet_diluteBand _ _).nullMeasurableSet (1:ℂ)
    (Or.inr (diluteBand_finite hD).ne)

theorem mask_self (d : ℕ) (D : ℝ) : IsSelfAdjoint ((mask d D).operator volume) := by
  apply BoundedSymbol.operator_selfAdjoint
  intro ξ
  by_cases h : ξ ∈ diluteBand d D
  · simp [mask_in h]
  · simp [mask_out h]

theorem mask_coefficient (d : ℕ) (D : ℝ) :
    coefficientSymbolMultiplier (radius d) (mask d D) = (weight d D).operator := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coefficientSymbolMultiplier_coeFn (radius d) (mask d D) u,
    (weight d D).operator_coeFn u] with ξ hx hy
  rw [hx,hy]
  by_cases h : ξ ∈ diluteBand d D <;> simp [weight,mask,h]

end Dilute
end HighDimensionalNeumannPolya
