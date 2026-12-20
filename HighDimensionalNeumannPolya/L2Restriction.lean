module

public import HighDimensionalNeumannPolya.ComplexSobolev
public import HighDimensionalNeumannPolya.Heat

/-!
Actual restriction from whole-space complex `L²` to an arbitrary Euclidean
open set, and its composition with the unitary inverse Fourier transform.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def restrictionValue (Ω : Opens (Point d)) (f : FreeL2 d) : L2 Ω :=
  ((Lp.memLp f).restrict (Ω : Set (Point d))).toLp (f : Point d → ℂ)

theorem restrictionValue_coeFn (Ω : Opens (Point d)) (f : FreeL2 d) :
    restrictionValue Ω f =ᵐ[volume.restrict (Ω : Set (Point d))] (f : Point d → ℂ) :=
  ((Lp.memLp f).restrict (Ω : Set (Point d))).coeFn_toLp

def restrictionLinear (Ω : Opens (Point d)) : FreeL2 d →ₗ[ℂ] L2 Ω where
  toFun := restrictionValue Ω
  map_add' f g := by
    apply Lp.ext
    filter_upwards [restrictionValue_coeFn Ω (f + g), restrictionValue_coeFn Ω f,
      restrictionValue_coeFn Ω g, ae_restrict_of_ae (Lp.coeFn_add f g),
      Lp.coeFn_add (restrictionValue Ω f) (restrictionValue Ω g)] with x hfg hf hg ha hb
    rw [hfg, ha, hb]
    change f x + g x = restrictionValue Ω f x + restrictionValue Ω g x
    rw [hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [restrictionValue_coeFn Ω (c • f), restrictionValue_coeFn Ω f,
      ae_restrict_of_ae (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (restrictionValue Ω f)] with x hcf hf ha hb
    simp only [RingHom.id_apply]
    rw [hcf, ha, hb]
    change c • f x = c • restrictionValue Ω f x
    rw [hf]

theorem norm_restrictionValue_le (Ω : Opens (Point d)) (f : FreeL2 d) :
    ‖restrictionValue Ω f‖ ≤ ‖f‖ := by
  rw [restrictionValue, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

def restriction (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] L2 Ω :=
  (restrictionLinear Ω).mkContinuous 1
    (fun f => by
      change ‖restrictionValue Ω f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using norm_restrictionValue_le Ω f)

theorem restriction_coeFn (Ω : Opens (Point d)) (f : FreeL2 d) :
    restriction Ω f =ᵐ[volume.restrict (Ω : Set (Point d))] (f : Point d → ℂ) :=
  restrictionValue_coeFn Ω f

theorem norm_restriction_le_one (Ω : Opens (Point d)) : ‖restriction Ω‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖restrictionValue Ω f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_restrictionValue_le Ω f

/-- The unweighted Fourier trial map at the level of values. -/
def fourierRestriction (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] L2 Ω :=
  (restriction Ω).comp (fourierInvCLM ℂ (FreeL2 d))

theorem fourierRestriction_apply (Ω : Opens (Point d)) (f : FreeL2 d) :
    fourierRestriction Ω f = restriction Ω (𝓕⁻ f) := rfl

theorem fourierRestriction_coeFn (Ω : Opens (Point d)) (f : FreeL2 d) :
    fourierRestriction Ω f =ᵐ[volume.restrict (Ω : Set (Point d))] (𝓕⁻ f : FreeL2 d) :=
  restriction_coeFn Ω (𝓕⁻ f)

theorem norm_fourierRestriction_apply_le (Ω : Opens (Point d)) (f : FreeL2 d) :
    ‖fourierRestriction Ω f‖ ≤ ‖f‖ :=
  (norm_restrictionValue_le Ω (𝓕⁻ f)).trans_eq
    ((Lp.fourierTransformₗᵢ (Point d) ℂ).symm.norm_map f)

theorem norm_fourierRestriction_le_one (Ω : Opens (Point d)) :
    ‖fourierRestriction Ω‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa only [one_mul] using norm_fourierRestriction_apply_le Ω f

end HighDimensionalNeumannPolya.ComplexNeumann
