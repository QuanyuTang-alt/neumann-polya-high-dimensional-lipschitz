module

public import HighDimensionalNeumannPolya.WeakSobolevCutoff

/-!
Restriction between actual weak Sobolev graphs on nested Euclidean open
sets. Tests are included in the larger open set; their compact support
makes both weak identities identical to the corresponding global integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ} {Ω U : Opens (Point d)}

def testFunctionInclusion (hΩU : Ω ≤ U) (φ : 𝓓(Ω, ℝ)) : 𝓓(U, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩU⟩

theorem testDerivative_zero_compl (φ : 𝓓(Ω, ℝ)) (i : Fin d)
    {x : Point d} (hx : x ∉ (Ω : Set (Point d))) :
    fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
  have h := (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
    𝓓(Ω, ℝ)).zero_on_compl hx
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv] at h
  exact h

theorem test_setIntegral_eq_integral (hΩU : Ω ≤ U) (φ : 𝓓(Ω, ℝ))
    (v : Point d → ℂ) :
    (∫ x in (U : Set (Point d)), φ x • v x) = ∫ x, φ x • v x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hxΩ : x ∉ (Ω : Set (Point d)) := fun h => hx (hΩU h)
  simp only [φ.zero_on_compl hxΩ, Pi.zero_apply, zero_smul]

theorem testDerivative_setIntegral_eq_integral (hΩU : Ω ≤ U)
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) (v : Point d → ℂ) :
    (∫ x in (U : Set (Point d)),
      fderiv ℝ φ x (EuclideanSpace.single i 1) • v x) =
    ∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • v x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hxΩ : x ∉ (Ω : Set (Point d)) := fun h => hx (hΩU h)
  simp only [testDerivative_zero_compl φ i hxΩ, zero_smul]

def openRestrictionValue (hΩU : Ω ≤ U) (u : L2 U) : L2 Ω :=
  ((Lp.memLp u).mono_measure (Measure.restrict_mono_set volume hΩU)).toLp
    (u : Point d → ℂ)

theorem openRestrictionValue_coeFn (hΩU : Ω ≤ U) (u : L2 U) :
    openRestrictionValue hΩU u =ᵐ[volume.restrict (Ω : Set (Point d))]
      (u : Point d → ℂ) :=
  ((Lp.memLp u).mono_measure (Measure.restrict_mono_set volume hΩU)).coeFn_toLp

def openRestrictionLinear (hΩU : Ω ≤ U) : L2 U →ₗ[ℂ] L2 Ω where
  toFun := openRestrictionValue hΩU
  map_add' u v := by
    apply Lp.ext
    filter_upwards [openRestrictionValue_coeFn hΩU (u + v),
      openRestrictionValue_coeFn hΩU u, openRestrictionValue_coeFn hΩU v,
      ae_restrict_of_ae_restrict_of_subset hΩU (Lp.coeFn_add u v),
      Lp.coeFn_add (openRestrictionValue hΩU u) (openRestrictionValue hΩU v)]
      with x huv hu hv ha hb
    rw [huv, ha, hb]
    change u x + v x = openRestrictionValue hΩU u x + openRestrictionValue hΩU v x
    rw [hu, hv]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [openRestrictionValue_coeFn hΩU (c • u),
      openRestrictionValue_coeFn hΩU u,
      ae_restrict_of_ae_restrict_of_subset hΩU (Lp.coeFn_smul c u),
      Lp.coeFn_smul c (openRestrictionValue hΩU u)] with x hcu hu ha hb
    simp only [RingHom.id_apply]
    rw [hcu, ha, hb]
    change c • u x = c • openRestrictionValue hΩU u x
    rw [hu]

def openRestrictionGradient (hΩU : Ω ≤ U) (g : GradientL2 U) : GradientL2 Ω :=
  WithLp.toLp 2 (fun i => openRestrictionLinear hΩU (g i))

theorem IsWeakGradient.restrict {u : L2 U} {g : GradientL2 U}
    (hu : IsWeakGradient u g) (hΩU : Ω ≤ U) :
    IsWeakGradient (openRestrictionLinear hΩU u) (openRestrictionGradient hΩU g) := by
  intro i φ
  have h := hu i (testFunctionInclusion hΩU φ)
  change (∫ x in (U : Set (Point d)),
    fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) =
    -(∫ x in (U : Set (Point d)), φ x • g i x) at h
  rw [testDerivative_setIntegral_eq_integral hΩU,
    test_setIntegral_eq_integral hΩU] at h
  have ha :
      (∫ x in (Ω : Set (Point d)),
        fderiv ℝ φ x (EuclideanSpace.single i 1) • openRestrictionLinear hΩU u x) =
      ∫ x in (Ω : Set (Point d)),
        fderiv ℝ φ x (EuclideanSpace.single i 1) • u x := by
    apply integral_congr_ae
    filter_upwards [openRestrictionValue_coeFn hΩU u] with x hx
    rw [show openRestrictionLinear hΩU u x = u x from hx]
  have hb :
      (∫ x in (Ω : Set (Point d)), φ x • openRestrictionGradient hΩU g i x) =
      ∫ x in (Ω : Set (Point d)), φ x • g i x := by
    apply integral_congr_ae
    filter_upwards [openRestrictionValue_coeFn hΩU (g i)] with x hx
    rw [show openRestrictionGradient hΩU g i x = g i x from hx]
  rw [ha, hb, testDerivative_setIntegral_eq_integral (le_refl Ω),
    test_setIntegral_eq_integral (le_refl Ω)]
  exact h

def sobolevRestrictionLinear (hΩU : Ω ≤ U) : Sobolev U →ₗ[ℂ] Sobolev Ω where
  toFun u := ⟨WithLp.toLp 2
    (openRestrictionLinear hΩU (value U u), openRestrictionGradient hΩU (gradient U u)),
      u.property.restrict hΩU⟩
  map_add' u v := by
    apply value_injective Ω
    change openRestrictionLinear hΩU (value U (u + v)) = _
    simp only [map_add]
    rfl
  map_smul' c u := by
    apply value_injective Ω
    change openRestrictionLinear hΩU (value U (c • u)) = _
    simp only [map_smul, RingHom.id_apply]
    rfl

theorem sobolevRestrictionLinear_value (hΩU : Ω ≤ U) (u : Sobolev U) :
    value Ω (sobolevRestrictionLinear hΩU u) = openRestrictionLinear hΩU (value U u) := rfl

theorem sobolevRestrictionLinear_gradient (hΩU : Ω ≤ U) (u : Sobolev U) (i : Fin d) :
    gradient Ω (sobolevRestrictionLinear hΩU u) i =
      openRestrictionLinear hΩU (gradient U u i) := rfl

end HighDimensionalNeumannPolya.ComplexNeumann
