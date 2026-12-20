module

public import HighDimensionalNeumannPolya.ComplexSobolev
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
Restrictions of genuine smooth complex functions to arbitrary Euclidean
open sets. Integration by parts is proved against the actual test functions;
neither a boundary condition nor a regular boundary is required.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def coordinateDeriv (f : Point d → ℂ) (i : Fin d) (x : Point d) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem continuous_coordinateDeriv {f : Point d → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (coordinateDeriv f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem integration_by_parts_smooth {Ω : Opens (Point d)} {f : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    (∫ x in (Ω : Set (Point d)),
      (fderiv ℝ φ x (EuclideanSpace.single i 1)) • f x) =
    -(∫ x in (Ω : Set (Point d)), φ x • coordinateDeriv f i x) := by
  let v : Point d := EuclideanSpace.single i 1
  have hc : Continuous (fun x => fderiv ℝ φ x v) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    φ.hasCompactSupport.fderiv_apply ℝ v
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume)
    ((hc.smul hf.continuous).integrable_of_hasCompactSupport hφ.smul_right)
    ((φ.continuous.smul (continuous_coordinateDeriv hf i)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right)
    ((φ.continuous.smul hf.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right)
    (fun x _ => (φ.contDiff.differentiable (by simp)).differentiableAt)
    (fun x _ => (hf.differentiable (by norm_num)).differentiableAt)
  have hleft :
      (∫ x in (Ω : Set (Point d)), (fderiv ℝ φ x v) • f x) =
        ∫ x, (fderiv ℝ φ x v) • f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hder : fderiv ℝ φ x v = 0 := by
      have ht := (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).zero_on_compl hx
      rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
        (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
        at ht
      exact ht
    simp [hder]
  have hright :
      (∫ x in (Ω : Set (Point d)), φ x • coordinateDeriv f i x) =
        ∫ x, φ x • coordinateDeriv f i x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [φ.zero_on_compl hx])
  rw [hleft, hright]
  change _ = -(∫ x, φ x • fderiv ℝ f x v)
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

/-- A smooth function with square-integrable value and partial derivatives,
restricted to the actual complex weak Sobolev graph. -/
def ofSmooth {Ω : Opens (Point d)} {f : Point d → ℂ}
    (hf : ContDiff ℝ 1 f)
    (h₀ : MemLp f 2 (volume.restrict (Ω : Set (Point d))))
    (h₁ : ∀ i : Fin d, MemLp (coordinateDeriv f i) 2
      (volume.restrict (Ω : Set (Point d)))) : Sobolev Ω := by
  refine ⟨WithLp.toLp 2 (h₀.toLp f, WithLp.toLp 2 (fun i => (h₁ i).toLp _)), ?_⟩
  intro i φ
  have ha :
      (∫ x in (Ω : Set (Point d)),
        (fderiv ℝ φ x (EuclideanSpace.single i 1)) • h₀.toLp f x) =
      ∫ x in (Ω : Set (Point d)),
        (fderiv ℝ φ x (EuclideanSpace.single i 1)) • f x := by
    apply integral_congr_ae
    filter_upwards [h₀.coeFn_toLp] with x hx
    rw [hx]
  have hb :
      (∫ x in (Ω : Set (Point d)), φ x • (h₁ i).toLp _ x) =
      ∫ x in (Ω : Set (Point d)), φ x • coordinateDeriv f i x := by
    apply integral_congr_ae
    filter_upwards [(h₁ i).coeFn_toLp] with x hx
    rw [hx]
  change (∫ x in (Ω : Set (Point d)),
      (fderiv ℝ φ x (EuclideanSpace.single i 1)) • h₀.toLp f x) =
    -(∫ x in (Ω : Set (Point d)), φ x • (h₁ i).toLp _ x)
  rw [ha, hb]
  exact integration_by_parts_smooth hf φ i

theorem value_ofSmooth {Ω : Opens (Point d)} {f : Point d → ℂ}
    (hf : ContDiff ℝ 1 f)
    (h₀ : MemLp f 2 (volume.restrict (Ω : Set (Point d))))
    (h₁ : ∀ i : Fin d, MemLp (coordinateDeriv f i) 2
      (volume.restrict (Ω : Set (Point d)))) :
    value Ω (ofSmooth hf h₀ h₁) = h₀.toLp f := rfl

theorem gradient_ofSmooth {Ω : Opens (Point d)} {f : Point d → ℂ}
    (hf : ContDiff ℝ 1 f)
    (h₀ : MemLp f 2 (volume.restrict (Ω : Set (Point d))))
    (h₁ : ∀ i : Fin d, MemLp (coordinateDeriv f i) 2
      (volume.restrict (Ω : Set (Point d)))) (i : Fin d) :
    gradient Ω (ofSmooth hf h₀ h₁) i = (h₁ i).toLp _ := rfl

theorem smooth_memLp_of_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {f : Point d → ℂ}
    (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    MemLp f 2 (volume.restrict (Ω : Set (Point d))) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Point d))) :=
    ⟨by simpa using hfinite⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

end HighDimensionalNeumannPolya.ComplexNeumann
