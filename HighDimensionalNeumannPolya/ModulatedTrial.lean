module

public import HighDimensionalNeumannPolya.L2Multiplier
public import HighDimensionalNeumannPolya.TrialNorm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
The actual modulated Fourier trials `exp (i r · x) 𝓕⁻ f`.
The vector `r` is physical momentum, whereas the coefficient variable
uses mathlib's Fourier convention. The weak gradient is therefore
`exp (i r · x) (𝓕⁻ (2π i ξ_j f) + i r_j 𝓕⁻ f)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def phaseLinear (r : Point d) : Point d →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ r))

def phase (r : Point d) (x : Point d) : ℂ :=
  Complex.exp (phaseLinear r x)

theorem phase_eq (r x : Point d) :
    phase r x = Complex.exp (Complex.I * (⟪r, x⟫_ℝ : ℂ)) := rfl

theorem norm_phase (r x : Point d) : ‖phase r x‖ = 1 := by
  rw [phase_eq, Complex.norm_exp]
  simp

theorem contDiff_phase (r : Point d) : ContDiff ℝ (↑(⊤ : ℕ∞)) (phase r) :=
  (phaseLinear r).contDiff.cexp

theorem phaseLinear_single (r : Point d) (i : Fin d) :
    phaseLinear r (EuclideanSpace.single i 1) = Complex.I * (r i : ℂ) := by
  simp only [phaseLinear, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul]

theorem coordinateDeriv_phase (r : Point d) (i : Fin d) (x : Point d) :
    coordinateDeriv (phase r) i x = phase r x * (Complex.I * (r i : ℂ)) := by
  have h := ((phaseLinear r).hasFDerivAt (x := x)).cexp
  change HasFDerivAt (phase r) _ x at h
  rw [coordinateDeriv, h.fderiv, smul_apply, phaseLinear_single]
  rfl

def phaseSymbol (r : Point d) : BoundedSymbol (Point d) where
  symbol := phase r
  measurable := (contDiff_phase r).continuous.measurable
  bound := 1
  norm_le x := by rw [norm_phase]; rfl

def modulation (Ω : Opens (Point d)) (r : Point d) : L2 Ω →L[ℂ] L2 Ω :=
  (phaseSymbol r).operator (volume.restrict (Ω : Set (Point d)))

theorem modulation_coeFn (Ω : Opens (Point d)) (r : Point d) (u : L2 Ω) :
    modulation Ω r u =ᵐ[volume.restrict (Ω : Set (Point d))]
      fun x => phase r x * u x :=
  (phaseSymbol r).operator_coeFn _ u

theorem norm_modulation (Ω : Opens (Point d)) (r : Point d) (u : L2 Ω) :
    ‖modulation Ω r u‖ = ‖u‖ :=
  (phaseSymbol r).norm_operator_apply_of_unit _ (norm_phase r) u

theorem inner_modulation (Ω : Opens (Point d)) (r : Point d) (u v : L2 Ω) :
    ⟪modulation Ω r u, modulation Ω r v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (phaseSymbol r).inner_operator_of_unit _ (norm_phase r) u v

def modulatedFunction (r : Point d) (f : FreeL2 d) (x : Point d) : ℂ :=
  phase r x * 𝓕⁻ (f : Point d → ℂ) x

theorem contDiff_modulatedFunction {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (r : Point d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (modulatedFunction r f) :=
  (contDiff_phase r).mul (contDiff_inverseFourier hf)

theorem coordinateDeriv_modulatedFunction {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (r : Point d) (i : Fin d) (x : Point d) :
    coordinateDeriv (modulatedFunction r f) i x =
      phase r x * (coordinateDeriv (𝓕⁻ (f : Point d → ℂ)) i x +
        (Complex.I * (r i : ℂ)) * 𝓕⁻ (f : Point d → ℂ) x) := by
  have hp := ((contDiff_phase r).differentiable (by simp) x).hasFDerivAt
  have hf' := ((contDiff_inverseFourier hf).differentiable (by simp) x).hasFDerivAt
  have h := hp.mul hf'
  change HasFDerivAt (modulatedFunction r f) _ x at h
  rw [coordinateDeriv, h.fderiv]
  change phase r x * coordinateDeriv (𝓕⁻ (f : Point d → ℂ)) i x +
    𝓕⁻ (f : Point d → ℂ) x * coordinateDeriv (phase r) i x = _
  rw [coordinateDeriv_phase]
  ring

theorem norm_modulatedFunction_le {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (r x : Point d) :
    ‖modulatedFunction r f x‖ ≤ ∫ ξ, ‖f ξ‖ := by
  rw [modulatedFunction, norm_mul, norm_phase, one_mul]
  exact norm_inverseFourier_le hf x

theorem norm_coordinateDeriv_modulatedFunction_le {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (r : Point d) (i : Fin d) (x : Point d) :
    ‖coordinateDeriv (modulatedFunction r f) i x‖ ≤
      inverseFourierDerivativeBound f + |r i| * ∫ ξ, ‖f ξ‖ := by
  rw [coordinateDeriv_modulatedFunction hf, norm_mul, norm_phase, one_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (norm_coordinateDeriv_inverseFourier_le hf i x)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_inverseFourier_le hf x) (abs_nonneg _)

def modulatedTrial (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (r : Point d) : Sobolev Ω :=
  ofSmooth ((contDiff_modulatedFunction hf r).of_le (by simp))
    (smooth_memLp_of_bound Ω hfinite (contDiff_modulatedFunction hf r).continuous
      (∫ ξ, ‖f ξ‖) (norm_modulatedFunction_le hf r))
    (fun i => smooth_memLp_of_bound Ω hfinite
      (continuous_coordinateDeriv ((contDiff_modulatedFunction hf r).of_le (by simp)) i)
      (inverseFourierDerivativeBound f + |r i| * ∫ ξ, ‖f ξ‖)
      (norm_coordinateDeriv_modulatedFunction_le hf r i))

theorem modulatedTrial_value_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (r : Point d) :
    value Ω (modulatedTrial Ω hfinite f hf r) =ᵐ[volume.restrict (Ω : Set (Point d))]
      modulatedFunction r f :=
  (smooth_memLp_of_bound Ω hfinite (contDiff_modulatedFunction hf r).continuous
    (∫ ξ, ‖f ξ‖) (norm_modulatedFunction_le hf r)).coeFn_toLp

theorem modulatedTrial_gradient_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (r : Point d) (i : Fin d) :
    gradient Ω (modulatedTrial Ω hfinite f hf r) i
      =ᵐ[volume.restrict (Ω : Set (Point d))]
      coordinateDeriv (modulatedFunction r f) i :=
  (smooth_memLp_of_bound Ω hfinite
    (continuous_coordinateDeriv ((contDiff_modulatedFunction hf r).of_le (by simp)) i)
    (inverseFourierDerivativeBound f + |r i| * ∫ ξ, ‖f ξ‖)
    (norm_coordinateDeriv_modulatedFunction_le hf r i)).coeFn_toLp

theorem modulatedTrial_value_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (r : Point d) :
    value Ω (modulatedTrial Ω hfinite f hf r) =
      modulation Ω r (fourierRestriction Ω f) := by
  apply Lp.ext
  filter_upwards [modulatedTrial_value_coeFn Ω hfinite f hf r,
    modulation_coeFn Ω r (fourierRestriction Ω f), fourierRestriction_coeFn Ω f,
    ae_restrict_of_ae (s := (Ω : Set (Point d)))
      (inverseFourierL2_ae_eq_integral f (frequency_integrable hf))]
    with x ht hm hr hi
  rw [ht, hm, hr, hi]
  rfl

theorem modulatedTrial_gradient_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (r : Point d) (i : Fin d) :
    gradient Ω (modulatedTrial Ω hfinite f hf r) i =
      modulation Ω r (fourierRestriction Ω (coordinateMultiplier hf i) +
        (Complex.I * (r i : ℂ)) • fourierRestriction Ω f) := by
  apply Lp.ext
  filter_upwards [modulatedTrial_gradient_coeFn Ω hfinite f hf r i,
    modulation_coeFn Ω r (fourierRestriction Ω (coordinateMultiplier hf i) +
      (Complex.I * (r i : ℂ)) • fourierRestriction Ω f),
    Lp.coeFn_add (fourierRestriction Ω (coordinateMultiplier hf i))
      ((Complex.I * (r i : ℂ)) • fourierRestriction Ω f),
    Lp.coeFn_smul (Complex.I * (r i : ℂ)) (fourierRestriction Ω f),
    (frequencyTrial_gradient_coeFn Ω hfinite f hf i).symm.trans
      (by rw [frequencyTrial_gradient_eq]),
    (frequencyTrial_value_coeFn Ω hfinite f hf).symm.trans
      (by rw [frequencyTrial_value_eq])]
    with x ht hm ha hs hd hv
  rw [ht, coordinateDeriv_modulatedFunction hf, hm, ha, Pi.add_apply, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hd, hv]

theorem modulatedTrial_mass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (r : Point d) :
    (mass (modulatedTrial Ω hfinite f hf r) (modulatedTrial Ω hfinite f hf r)).re =
      ‖fourierRestriction Ω f‖ ^ 2 := by
  change RCLike.re (inner ℂ (value Ω (modulatedTrial Ω hfinite f hf r))
    (value Ω (modulatedTrial Ω hfinite f hf r))) = _
  rw [inner_self_eq_norm_sq, modulatedTrial_value_eq, norm_modulation]

theorem modulatedTrial_energy (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (r : Point d) :
    (energy (modulatedTrial Ω hfinite f hf r) (modulatedTrial Ω hfinite f hf r)).re =
      ∑ i : Fin d, ‖fourierRestriction Ω (coordinateMultiplier hf i) +
        (Complex.I * (r i : ℂ)) • fourierRestriction Ω f‖ ^ 2 := by
  change RCLike.re (inner ℂ (gradient Ω (modulatedTrial Ω hfinite f hf r))
    (gradient Ω (modulatedTrial Ω hfinite f hf r))) = _
  rw [inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [modulatedTrial_gradient_eq, norm_modulation]

def modulatedTrialLinear (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) (r : Point d) :
    frequencySpace (d := d) R →ₗ[ℂ] Sobolev Ω where
  toFun f := modulatedTrial Ω hfinite f.val (frequencySpace_hasSupport f) r
  map_add' f g := by
    apply value_injective Ω
    rw [map_add, modulatedTrial_value_eq, modulatedTrial_value_eq, modulatedTrial_value_eq]
    change modulation Ω r (fourierRestriction Ω (f.val + g.val)) = _
    rw [map_add, map_add]
  map_smul' c f := by
    apply value_injective Ω
    rw [map_smul, modulatedTrial_value_eq, modulatedTrial_value_eq]
    change modulation Ω r (fourierRestriction Ω (c • f.val)) = _
    rw [map_smul, map_smul]
    rfl

end HighDimensionalNeumannPolya.ComplexNeumann
