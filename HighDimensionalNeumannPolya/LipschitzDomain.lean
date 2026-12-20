module

public import NeumannProduct.LipschitzGeometry
public import HighDimensionalNeumannPolya.HeatContent
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Section 1. The class of domains is defined by geometry alone.
No bound on chart radii, Lipschitz constants or volume is fixed. -/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped ENNReal

namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

/-- A nonempty connected bounded open set which is locally a Lipschitz
epigraph in rigid coordinates at each boundary point. -/
structure LipschitzDomain (d : ℕ) where
  domain : Opens (Point d)
  connected : IsConnected (domain : Set (Point d))
  bounded : Bornology.IsBounded (domain : Set (Point d))
  boundary : NeumannProduct.HasLipschitzBoundary (domain : Set (Point d))

namespace LipschitzDomain
variable {d : ℕ} (Ω : LipschitzDomain d)

/-- Every set satisfying exactly the geometric assumptions gives such a domain. -/
def ofSet (U : Set (Point d)) (hU : NeumannProduct.IsBoundedLipschitzDomain U) :
    LipschitzDomain d :=
  ⟨⟨U, hU.1⟩, hU.2.1, hU.2.2.1, hU.2.2.2⟩

theorem geometric : NeumannProduct.IsBoundedLipschitzDomain (Ω.domain : Set (Point d)) :=
  ⟨Ω.domain.isOpen, Ω.connected, Ω.bounded, Ω.boundary⟩

theorem nonempty : (Ω.domain : Set (Point d)).Nonempty := Ω.connected.nonempty

theorem volume_pos : 0 < volume (Ω.domain : Set (Point d)) :=
  Ω.domain.isOpen.measure_pos volume Ω.nonempty

theorem volume_lt_top : volume (Ω.domain : Set (Point d)) < ∞ :=
  Ω.bounded.measure_lt_top

/-- Lebesgue volume in real units. -/
def vol : ℝ := domainVolume (Ω.domain : Set (Point d))

theorem vol_pos : 0 < Ω.vol := domainVolume_pos Ω.volume_pos Ω.volume_lt_top

/-- The Weyl term with real exponent even in odd dimension. -/
def W (E : ℝ) : ℝ := omega d * Ω.vol / (2 * Real.pi) ^ d * E ^ ((d : ℝ) / 2)

theorem W_eq_weyl {E : ℝ} (hE : 0 < E) : Ω.W E = weyl d Ω.vol E := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hpow : (4 * Real.pi ^ 2) ^ ((d : ℝ) / 2) = (2 * Real.pi) ^ d := by
    rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ (2 : ℕ) by ring,
      ← Real.rpow_natCast_mul hπ.le]
    rw [show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring, Real.rpow_natCast]
  rw [W, weyl, Real.div_rpow hE.le (by positivity), hpow]
  ring

theorem W_pos {E : ℝ} (hE : 0 < E) : 0 < Ω.W E :=
  (Ω.W_eq_weyl hE).symm ▸ weyl_pos d Ω.vol_pos hE

/-- Free heat loss at time d/(8E), evaluated on the whole-space indicator. -/
def alpha (E : ℝ) (hE : 0 < E) : ℝ := heatLoss Ω.domain Ω.volume_lt_top E hE

theorem alpha_pos (hd : 0 < d) {E : ℝ} (hE : 0 < E) : 0 < Ω.alpha E hE :=
  heatLoss_pos hd Ω.domain Ω.volume_lt_top Ω.volume_pos E hE

theorem alpha_lt_one {E : ℝ} (hE : 0 < E) : Ω.alpha E hE < 1 :=
  heatLoss_lt_one Ω.domain Ω.volume_lt_top Ω.volume_pos E hE

theorem W_strict_gain (hd : 0 < d) {c E : ℝ} (hc : 0 < c) (hE : 0 < E) :
    Ω.W E < (1 + c * Ω.alpha E hE) * Ω.W E := by
  have h := mul_pos (mul_pos hc (Ω.alpha_pos hd hE)) (Ω.W_pos hE)
  linarith

end LipschitzDomain
end HighDimensionalNeumannPolya
