module

public import HighDimensionalNeumannPolya.IntegrableDensitySandwich
public import HighDimensionalNeumannPolya.SpatialCutoffOperators

/-!
A bounded measurable real vector density and its common square-root
factorization. The root vector has squared norm equal to the original
vector's norm, including at its zeros.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

structure BoundedVectorDensity (d : ℕ) where
  value : Point d → Point d
  measurable : Measurable value
  bound : ℝ≥0
  norm_le : ∀ x, ‖value x‖ ≤ bound

namespace BoundedVectorDensity

variable {d : ℕ}

def component (q : BoundedVectorDensity d) (i : Fin d) : BoundedSymbol (Point d) where
  symbol x := (q.value x i : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp q.measurable)
  bound := q.bound
  norm_le x := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (q.value x) i).trans (q.norm_le x)

def rootVector (q : BoundedVectorDensity d) (x : Point d) : Point d :=
  (Real.sqrt ‖q.value x‖)⁻¹ • q.value x

theorem rootVector_norm (q : BoundedVectorDensity d) (x : Point d) :
    ‖q.rootVector x‖ = Real.sqrt ‖q.value x‖ := by
  rw [rootVector, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul, Real.div_sqrt]

theorem rootVector_norm_sq (q : BoundedVectorDensity d) (x : Point d) :
    ‖q.rootVector x‖ ^ 2 = ‖q.value x‖ := by
  rw [q.rootVector_norm, Real.sq_sqrt (norm_nonneg _)]

theorem measurable_rootVector (q : BoundedVectorDensity d) :
    Measurable q.rootVector :=
  (q.measurable.norm.sqrt.inv).smul q.measurable

def absoluteRoot (q : BoundedVectorDensity d) : BoundedSymbol (Point d) where
  symbol x := (Real.sqrt ‖q.value x‖ : ℂ)
  measurable := Complex.measurable_ofReal.comp q.measurable.norm.sqrt
  bound := ⟨Real.sqrt q.bound, Real.sqrt_nonneg _⟩
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (q.norm_le x)

def rootComponent (q : BoundedVectorDensity d) (i : Fin d) : BoundedSymbol (Point d) where
  symbol x := (q.rootVector x i : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp q.measurable_rootVector)
  bound := ⟨Real.sqrt q.bound, Real.sqrt_nonneg _⟩
  norm_le x := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (q.rootVector x) i).trans
      ((q.rootVector_norm x).le.trans (Real.sqrt_le_sqrt (q.norm_le x)))

theorem absoluteRoot_norm_sq (q : BoundedVectorDensity d) (x : Point d) :
    ‖q.absoluteRoot.symbol x‖ ^ 2 = ‖q.value x‖ := by
  change ‖(Real.sqrt ‖q.value x‖ : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (norm_nonneg _)]

theorem rootComponent_norm_sq_le (q : BoundedVectorDensity d) (i : Fin d) (x : Point d) :
    ‖(q.rootComponent i).symbol x‖ ^ 2 ≤ ‖q.value x‖ := by
  rw [← q.rootVector_norm_sq x]
  change ‖(q.rootVector x i : ℂ)‖ ^ 2 ≤ _
  rw [Complex.norm_real]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2

theorem root_product (q : BoundedVectorDensity d) (i : Fin d) (x : Point d) :
    (starRingEnd ℂ) ((q.rootComponent i).symbol x) * q.absoluteRoot.symbol x =
      (q.component i).symbol x := by
  change (starRingEnd ℂ) (q.rootVector x i : ℂ) *
    (Real.sqrt ‖q.value x‖ : ℂ) = (q.value x i : ℂ)
  rw [Complex.conj_ofReal, rootVector, PiLp.smul_apply, smul_eq_mul]
  by_cases hz : ‖q.value x‖ = 0
  · have hv := norm_eq_zero.mp hz
    simp only [hv, PiLp.zero_apply, mul_zero, Complex.ofReal_zero, zero_mul]
  · have hs : Real.sqrt ‖q.value x‖ ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).ne'
    push_cast
    have hs' : (Real.sqrt ‖q.value x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp

theorem roots_memLp (q : BoundedVectorDensity d) (hq : Integrable q.value) :
    MemLp q.absoluteRoot.symbol 2 volume ∧
      ∀ i : Fin d, MemLp (q.rootComponent i).symbol 2 volume := by
  refine ⟨(memLp_two_iff_integrable_sq_norm
    q.absoluteRoot.measurable.aestronglyMeasurable).mpr ?_, fun i =>
      (memLp_two_iff_integrable_sq_norm
        (q.rootComponent i).measurable.aestronglyMeasurable).mpr ?_⟩
  · simpa only [q.absoluteRoot_norm_sq] using hq.norm
  · exact hq.norm.mono'
      ((q.rootComponent i).measurable.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact q.rootComponent_norm_sq_le i x)

theorem component_integrable (q : BoundedVectorDensity d) (hq : Integrable q.value)
    (i : Fin d) : Integrable (q.component i).symbol := by
  have h := hq.norm.mono'
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp
      q.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => PiLp.norm_apply_le (q.value x) i)
  exact h.ofReal

end BoundedVectorDensity

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def spatialCutoffVectorDensity (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) :
    BoundedVectorDensity d where
  value := spatialCutoffQ1 Ω f
  measurable := hf.measurable_coefficients.2.2
  bound := ⟨L, hL⟩
  norm_le x := by
    change ‖spatialCutoffQ1 Ω f x‖ ≤ L
    apply (hf.coefficient_bounds hL x).2.2.2.1.trans
    by_cases hx : x ∈ spatialCutoffDefect Ω f
    · simp only [indicator_of_mem hx, le_refl]
    · simp only [indicator_of_notMem hx, hL]

theorem spatialCutoffVectorDensity_integrable
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Integrable (spatialCutoffVectorDensity hf hL).value :=
  (hf.coefficients_integrable_and_small hfinite hL).2.2.1

theorem spatialCutoffVectorDensity_component
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (i : Fin d) :
    (spatialCutoffVectorDensity hf hL).component i = spatialCutoffQ1Symbol hf hL i := rfl

end HighDimensionalNeumannPolya
