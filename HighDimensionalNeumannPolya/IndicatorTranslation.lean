module

public import HighDimensionalNeumannPolya.Translation
public import HighDimensionalNeumannPolya.HeatContent

/-!
The indicator-specific translation distance, its exact `L²` identity,
and the linear telescoping bound at integer displacement multiples.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def realIndicator (Ω : Opens (Point d)) : Point d → ℝ :=
  (Ω : Set (Point d)).indicator (fun _ => 1)

theorem integrable_realIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Integrable (realIndicator Ω) :=
  (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
    (integrableOn_const hfinite.ne)

theorem domainIndicator_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    domainIndicator Ω hfinite =ᵐ[volume] fun x => (realIndicator Ω x : ℂ) := by
  refine (indicatorConstLp_coeFn (p := 2) (hs := Ω.isOpen.measurableSet)
    (hμs := hfinite.ne) (c := (1 : ℂ))).trans ?_
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ (Ω : Set (Point d)) <;> simp [realIndicator, hx]

theorem integrable_domainIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Integrable (domainIndicator Ω hfinite : Point d → ℂ) :=
  ((integrable_realIndicator Ω hfinite).ofReal).congr
    (domainIndicator_coeFn Ω hfinite).symm

theorem indicator_sub_sq (Ω : Opens (Point d)) (x y : Point d) :
    |realIndicator Ω x - realIndicator Ω y| ^ 2 =
      |realIndicator Ω x - realIndicator Ω y| := by
  by_cases hx : x ∈ (Ω : Set (Point d)) <;>
    by_cases hy : y ∈ (Ω : Set (Point d)) <;>
    simp [realIndicator, hx, hy]

def indicatorTranslationDistance (Ω : Opens (Point d)) (y : Point d) : ℝ :=
  ∫ x, |realIndicator Ω (x + y) - realIndicator Ω x|

theorem integrable_indicatorTranslation (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (y : Point d) :
    Integrable (fun x => |realIndicator Ω (x + y) - realIndicator Ω x|) := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    (((integrable_realIndicator Ω hfinite).comp_add_right y).sub
      (integrable_realIndicator Ω hfinite)).norm

theorem indicatorTranslationDistance_nonneg (Ω : Opens (Point d)) (y : Point d) :
    0 ≤ indicatorTranslationDistance Ω y :=
  integral_nonneg fun _ => abs_nonneg _

theorem indicatorTranslationDistance_eq_norm_sq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (y : Point d) :
    indicatorTranslationDistance Ω y =
      ‖spatialTranslation y (domainIndicator Ω hfinite) - domainIndicator Ω hfinite‖ ^ 2 := by
  rw [← integral_norm_sq]
  apply integral_congr_ae
  have htrans := (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp
    (domainIndicator_coeFn Ω hfinite)
  filter_upwards [domainIndicator_coeFn Ω hfinite, htrans,
    spatialTranslation_coeFn y (domainIndicator Ω hfinite),
    Lp.coeFn_sub (spatialTranslation y (domainIndicator Ω hfinite))
      (domainIndicator Ω hfinite)] with x hi ht hs hsub
  rw [hsub]
  change |realIndicator Ω (x + y) - realIndicator Ω x| =
    ‖spatialTranslation y (domainIndicator Ω hfinite) x - domainIndicator Ω hfinite x‖ ^ 2
  change domainIndicator Ω hfinite (x + y) = (realIndicator Ω (x + y) : ℂ) at ht
  rw [hs, hi, ht, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    indicator_sub_sq]

theorem continuous_indicatorTranslationDistance (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Continuous (indicatorTranslationDistance Ω) := by
  have h : indicatorTranslationDistance Ω =
      fun y => ‖spatialTranslation y (domainIndicator Ω hfinite) -
        domainIndicator Ω hfinite‖ ^ 2 := by
    funext y
    exact indicatorTranslationDistance_eq_norm_sq Ω hfinite y
  rw [h]
  exact ((continuous_spatialTranslation (domainIndicator Ω hfinite)).sub
    (continuous_const (y := domainIndicator Ω hfinite))).norm.pow 2

theorem indicatorTranslationDistance_add_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (y z : Point d) :
    indicatorTranslationDistance Ω (y + z) ≤
      indicatorTranslationDistance Ω y + indicatorTranslationDistance Ω z := by
  have hshift : Integrable (fun x =>
      |realIndicator Ω (x + z + y) - realIndicator Ω (x + z)|) :=
    (integrable_indicatorTranslation Ω hfinite y).comp_add_right z
  calc
    _ ≤ ∫ x, |realIndicator Ω (x + z + y) - realIndicator Ω (x + z)| +
        |realIndicator Ω (x + z) - realIndicator Ω x| := by
      apply integral_mono (integrable_indicatorTranslation Ω hfinite (y + z))
        (hshift.add (integrable_indicatorTranslation Ω hfinite z))
      intro x
      change |realIndicator Ω (x + (y + z)) - realIndicator Ω x| ≤
        |realIndicator Ω (x + z + y) - realIndicator Ω (x + z)| +
          |realIndicator Ω (x + z) - realIndicator Ω x|
      rw [add_comm y z, ← add_assoc]
      exact abs_sub_le _ _ _
    _ = _ := by
      rw [integral_add hshift (integrable_indicatorTranslation Ω hfinite z)]
      change (∫ x, (fun u => |realIndicator Ω (u + y) - realIndicator Ω u|) (x + z)) +
        indicatorTranslationDistance Ω z = _
      rw [integral_add_right_eq_self
        (fun u => |realIndicator Ω (u + y) - realIndicator Ω u|) z]
      rfl

theorem indicatorTranslationDistance_nsmul_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (n : ℕ) (y : Point d) :
    indicatorTranslationDistance Ω (n • y) ≤ (n : ℝ) * indicatorTranslationDistance Ω y := by
  induction n with
  | zero => simp [indicatorTranslationDistance]
  | succ n ih =>
    rw [succ_nsmul]
    exact (indicatorTranslationDistance_add_le Ω hfinite (n • y) y).trans
      (by simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
        add_le_add ih (le_refl (indicatorTranslationDistance Ω y)))

end HighDimensionalNeumannPolya
