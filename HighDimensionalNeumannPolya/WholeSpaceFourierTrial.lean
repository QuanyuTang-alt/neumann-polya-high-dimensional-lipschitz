module

public import HighDimensionalNeumannPolya.WholeSpaceCutoffIndex

/-!
The actual modulated band-limited Fourier trial belongs to `H¹(ℝᵈ)`.
Whole-space square integrability follows from Plancherel and the
coordinate multiplier, with no finite-volume premise on the full space.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem inverseFourier_memLp {R : ℝ≥0} {u : FreeL2 d}
    (hu : HasFrequencySupport R u) :
    MemLp (𝓕⁻ (u : Point d → ℂ)) 2 volume :=
  (memLp_congr_ae (inverseFourierL2_ae_eq_integral u (frequency_integrable hu))).mp
    (Lp.memLp (𝓕⁻ u : FreeL2 d))

theorem inverseFourierCoordinate_ae_eq {R : ℝ≥0} {u : FreeL2 d}
    (hu : HasFrequencySupport R u) (i : Fin d) :
    (𝓕⁻ (coordinateMultiplier hu i) : FreeL2 d) =ᵐ[volume]
      coordinateDeriv (𝓕⁻ (u : Point d → ℂ)) i := by
  have hi := inverseFourierL2_ae_eq_integral (coordinateMultiplier hu i)
    (frequency_integrable (coordinateMultiplier_support hu i))
  have he : 𝓕⁻ (coordinateMultiplier hu i : Point d → ℂ) =
      coordinateDeriv (𝓕⁻ (u : Point d → ℂ)) i := by
    rw [coordinateDeriv_inverseFourier_eq hu i]
    ext x
    exact Real.fourierInv_congr_ae (coordinateMultiplier_coeFn hu i) x
  rw [he] at hi
  exact hi

theorem inverseFourierCoordinate_memLp {R : ℝ≥0} {u : FreeL2 d}
    (hu : HasFrequencySupport R u) (i : Fin d) :
    MemLp (coordinateDeriv (𝓕⁻ (u : Point d → ℂ)) i) 2 volume :=
  (memLp_congr_ae (inverseFourierCoordinate_ae_eq hu i)).mp
    (Lp.memLp (𝓕⁻ (coordinateMultiplier hu i) : FreeL2 d))

theorem phase_mul_memLp (r : Point d) {v : Point d → ℂ} (hv : MemLp v 2 volume) :
    MemLp (fun x => phase r x * v x) 2 volume := by
  apply hv.of_le_mul (c := 1)
  · exact (contDiff_phase r).continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by rw [norm_mul, norm_phase, one_mul]

theorem modulatedFunction_memLp {R : ℝ≥0} {u : FreeL2 d}
    (hu : HasFrequencySupport R u) (r : Point d) :
    MemLp (modulatedFunction r u) 2 volume :=
  phase_mul_memLp r (inverseFourier_memLp hu)

theorem modulatedFunction_derivative_memLp {R : ℝ≥0} {u : FreeL2 d}
    (hu : HasFrequencySupport R u) (r : Point d) (i : Fin d) :
    MemLp (coordinateDeriv (modulatedFunction r u) i) 2 volume := by
  have h := phase_mul_memLp r ((inverseFourierCoordinate_memLp hu i).add
    ((inverseFourier_memLp hu).const_mul (Complex.I * (r i : ℂ))))
  exact (memLp_congr_ae (Filter.Eventually.of_forall fun x =>
    coordinateDeriv_modulatedFunction hu r i x)).mpr h

def wholeSpaceModulatedTrial {R : ℝ≥0} (u : FreeL2 d)
    (hu : HasFrequencySupport R u) (r : Point d) : Sobolev (⊤ : Opens (Point d)) :=
  ofSmooth ((contDiff_modulatedFunction hu r).of_le (by simp))
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using modulatedFunction_memLp hu r)
    (fun i => by simpa only [Opens.coe_top, Measure.restrict_univ] using
      modulatedFunction_derivative_memLp hu r i)

theorem wholeSpaceModulatedTrial_value_coeFn {R : ℝ≥0} (u : FreeL2 d)
    (hu : HasFrequencySupport R u) (r : Point d) :
    value ⊤ (wholeSpaceModulatedTrial u hu r) =ᵐ[volume] modulatedFunction r u := by
  have h₀ : MemLp (modulatedFunction r u) 2
      (volume.restrict ((⊤ : Opens (Point d)) : Set (Point d))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using modulatedFunction_memLp hu r
  have h := h₀.coeFn_toLp
  change value ⊤ (wholeSpaceModulatedTrial u hu r) =ᵐ[
      volume.restrict ((⊤ : Opens (Point d)) : Set (Point d))] modulatedFunction r u at h
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

theorem wholeSpaceModulatedTrial_value {R : ℝ≥0} (u : FreeL2 d)
    (hu : HasFrequencySupport R u) (r : Point d) :
    value ⊤ (wholeSpaceModulatedTrial u hu r) = modulation ⊤ r (fourierRestriction ⊤ u) := by
  apply Lp.ext
  have h := wholeSpaceModulatedTrial_value_coeFn u hu r
  filter_upwards [ae_restrict_of_ae h, modulation_coeFn ⊤ r (fourierRestriction ⊤ u),
    fourierRestriction_coeFn ⊤ u,
    ae_restrict_of_ae (inverseFourierL2_ae_eq_integral u (frequency_integrable hu))]
    with x ht hm hr hi
  rw [ht, hm, hr, hi]
  rfl

def wholeSpaceFrozenTrialLinear (R : ℝ≥0) (k : FrequencyWeight d R) (r : Point d) :
    frequencySpace (d := d) R →ₗ[ℂ] Sobolev (⊤ : Opens (Point d)) where
  toFun u := wholeSpaceModulatedTrial (k.operator u).val
    (frequencySpace_hasSupport (k.operator u)) r
  map_add' u v := by
    apply value_injective ⊤
    simp only [map_add, wholeSpaceModulatedTrial_value, Submodule.coe_add]
  map_smul' c u := by
    apply value_injective ⊤
    simp only [map_smul, wholeSpaceModulatedTrial_value, Submodule.coe_smul, RingHom.id_apply]

variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem wholeSpaceCutoffTrialLinear_modulated
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0} (u : FreeL2 d)
    (hu : HasFrequencySupport R u) (r : Point d) :
    wholeSpaceCutoffTrialLinear hf hL (wholeSpaceModulatedTrial u hu r) =
      spatialCutoffModulatedTrial hf hL hfinite u hu r := by
  apply value_injective Ω
  rw [wholeSpaceCutoffTrialLinear_value, spatialCutoffModulatedTrial_value,
    ← spatial_multiplier_commute_modulation]
  apply congrArg ((spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d))))
  apply Lp.ext
  filter_upwards [openRestrictionValue_coeFn le_top (value ⊤ (wholeSpaceModulatedTrial u hu r)),
    ae_restrict_of_ae (wholeSpaceModulatedTrial_value_coeFn u hu r),
    modulation_coeFn Ω r (fourierRestriction Ω u), fourierRestriction_coeFn Ω u,
    ae_restrict_of_ae (inverseFourierL2_ae_eq_integral u (frequency_integrable hu))]
    with x hr ht hm hf' hi
  change openRestrictionValue le_top (value ⊤ (wholeSpaceModulatedTrial u hu r)) x = _
  rw [hr, ht, hm, hf', hi]
  rfl

theorem wholeSpaceCutoffTrialLinear_frozen
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (k : FrequencyWeight d R) (r : Point d)
    (u : frequencySpace (d := d) R) :
    wholeSpaceCutoffTrialLinear hf hL (wholeSpaceFrozenTrialLinear R k r u) =
      spatialCutoffFrozenTrialLinear hf hL hfinite R k r u :=
  wholeSpaceCutoffTrialLinear_modulated hf hL hfinite (k.operator u).val
    (frequencySpace_hasSupport (k.operator u)) r

end HighDimensionalNeumannPolya
