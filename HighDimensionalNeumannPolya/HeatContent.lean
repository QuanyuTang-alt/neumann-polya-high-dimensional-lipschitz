module

public import HighDimensionalNeumannPolya.Heat
public import HighDimensionalNeumannPolya.Weyl
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
The manuscript's normalized heat loss on finite-volume Euclidean open sets.
The time is exactly `p / (4 E) = d / (8 E)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct

variable {d : ℕ}

/-- The whole-space complex `L²` indicator of a finite-volume open set. -/
def domainIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) : FreeL2 d :=
  indicatorConstLp 2 Ω.isOpen.measurableSet hfinite.ne (1 : ℂ)

theorem norm_domainIndicator_sq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    ‖domainIndicator Ω hfinite‖ ^ 2 = domainVolume (Ω : Set (Point d)) := by
  have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
    Ω.isOpen.measurableSet Ω.isOpen.measurableSet hfinite.ne hfinite.ne
  have hr := congrArg RCLike.re h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow, inter_self,
    RCLike.ofReal_re, domainIndicator, domainVolume, measureReal_def] using hr

theorem domainIndicator_ne_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) :
    domainIndicator Ω hfinite ≠ 0 := by
  intro h
  have hm := norm_domainIndicator_sq Ω hfinite
  rw [h, norm_zero, zero_pow (by norm_num)] at hm
  exact (domainVolume_pos hpos hfinite).ne' hm.symm

/-- The heat time `d / (8 E)` at positive energy. -/
def heatTime (d : ℕ) (E : ℝ) (hE : 0 < E) : ℝ≥0 :=
  ⟨(d : ℝ) / (8 * E), by positivity⟩

theorem heatTime_pos {d : ℕ} (hd : 0 < d) {E : ℝ} (hE : 0 < E) :
    0 < heatTime d E hE := by
  change 0 < (d : ℝ) / (8 * E)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos hd' (by positivity)

/-- The normalized free heat loss `α_E` from the manuscript. -/
def heatLoss (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (E : ℝ) (hE : 0 < E) : ℝ :=
  1 - heatPairing (heatTime d E hE) (domainIndicator Ω hfinite) /
    domainVolume (Ω : Set (Point d))

theorem heatLoss_eq_inner (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (E : ℝ) (hE : 0 < E) :
    heatLoss Ω hfinite E hE =
      1 - RCLike.re ⟪domainIndicator Ω hfinite,
        freeHeat (heatTime d E hE) (domainIndicator Ω hfinite)⟫_ℂ /
          domainVolume (Ω : Set (Point d)) := by
  rw [heatLoss, heatPairing_eq_inner]

theorem heatLoss_pos (hd : 0 < d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (E : ℝ) (hE : 0 < E) :
    0 < heatLoss Ω hfinite E hE := by
  have h := heatPairing_lt_norm_sq hd (heatTime_pos hd hE)
    (domainIndicator_ne_zero Ω hfinite hpos)
  rw [norm_domainIndicator_sq Ω hfinite] at h
  unfold heatLoss
  exact sub_pos.mpr ((div_lt_one (domainVolume_pos hpos hfinite)).mpr h)

theorem heatLoss_lt_one (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (E : ℝ) (hE : 0 < E) :
    heatLoss Ω hfinite E hE < 1 := by
  have h := div_pos (heatPairing_pos (heatTime d E hE)
    (domainIndicator_ne_zero Ω hfinite hpos)) (domainVolume_pos hpos hfinite)
  unfold heatLoss
  linarith

end HighDimensionalNeumannPolya
