module

public import HighDimensionalNeumannPolya.SupportedRadialEdges
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
A common smooth compact radial cutoff acts as the identity on each
of a finite list of compact profiles. This is an exact multiplier
identity, including every shift and dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def radialEndpointRadius (us : List CompactRadialProfile) : ℝ≥0 :=
  (us.map CompactRadialProfile.radius).sum

theorem le_radialEndpointRadius (us : List CompactRadialProfile)
    (u : CompactRadialProfile) (hu : u ∈ us) :
    u.radius ≤ radialEndpointRadius us := by
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)

def radialEndpointBump (R : ℝ≥0) : ContDiffBump (0 : ℝ) where
  rIn := R + 1
  rOut := R + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def radialEndpointCutoff (us : List CompactRadialProfile) : CompactRadialProfile where
  profile := radialEndpointBump (radialEndpointRadius us)
  smooth := (radialEndpointBump _).contDiff
  compact := (radialEndpointBump _).hasCompactSupport

theorem radialEndpointCutoff_eq_one (us : List CompactRadialProfile) (x : ℝ)
    (hx : ‖x‖ ≤ radialEndpointRadius us) :
    (radialEndpointCutoff us).profile x = 1 := by
  apply (radialEndpointBump _).one_of_mem_closedBall
  change dist x 0 ≤ (radialEndpointRadius us : ℝ) + 1
  rw [dist_zero_right]
  linarith only [hx]

theorem radialEndpointCutoff_mul_profile (us : List CompactRadialProfile)
    (u : CompactRadialProfile) (hu : u ∈ us) (x : ℝ) :
    (radialEndpointCutoff us).profile x * u.profile x = u.profile x := by
  by_cases hx : ‖x‖ ≤ radialEndpointRadius us
  · rw [radialEndpointCutoff_eq_one us x hx, one_mul]
  · have hz : u.profile x = 0 := by
      apply u.compact.exists_pos_le_norm.choose_spec.2
      change (u.radius : ℝ) ≤ ‖x‖
      have huR : (u.radius : ℝ) ≤ radialEndpointRadius us :=
        by exact_mod_cast le_radialEndpointRadius us u hu
      exact huR.trans (le_of_not_ge hx)
    rw [hz, mul_zero]

theorem radialEndpointCutoff_profile_mul (us : List CompactRadialProfile)
    (u : CompactRadialProfile) (hu : u ∈ us) (x : ℝ) :
    u.profile x * (radialEndpointCutoff us).profile x = u.profile x := by
  rw [mul_comm]
  exact radialEndpointCutoff_mul_profile us u hu x

variable {d : ℕ}

theorem radialEndpointCutoff_operator_mul (us : List CompactRadialProfile)
    (u : CompactRadialProfile) (hu : u ∈ us) (v : ℝ) :
    ((radialEndpointCutoff us).symbol (d := d) v).operator volume *
      (u.symbol v).operator volume = (u.symbol v).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change ((radialEndpointCutoff us).profile (shellX d v ξ) : ℂ) *
    (u.profile (shellX d v ξ) : ℂ) = (u.profile (shellX d v ξ) : ℂ)
  rw [← Complex.ofReal_mul, radialEndpointCutoff_mul_profile us u hu]

theorem radialEndpointCutoff_mul_operator (us : List CompactRadialProfile)
    (u : CompactRadialProfile) (hu : u ∈ us) (v : ℝ) :
    (u.symbol (d := d) v).operator volume *
      ((radialEndpointCutoff us).symbol v).operator volume = (u.symbol v).operator volume := by
  rw [boundedSymbol_operator_mul_comm]
  exact radialEndpointCutoff_operator_mul us u hu v

end HighDimensionalNeumannPolya
