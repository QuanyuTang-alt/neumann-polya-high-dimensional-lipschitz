module

public import HighDimensionalNeumannPolya.SpatialCutoffSmoothTrial

/-!
Multiplication by the real spatial cutoff on the entire weak Sobolev
graph. The product rule uses the test function `f * φ` in the actual
distributional identity, so the input need not have a smooth representative.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def cutoffTestFunction (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hf φ

theorem cutoffTestFunction_apply (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (φ : 𝓓(Ω, ℝ))
    (x : Point d) : cutoffTestFunction hf φ x = φ x * f x := rfl

theorem cutoffTestFunction_derivative (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) (x : Point d) :
    fderiv ℝ (cutoffTestFunction hf φ) x (EuclideanSpace.single i 1) =
      fderiv ℝ φ x (EuclideanSpace.single i 1) * f x +
        φ x * _root_.gradient f x i := by
  have he : (cutoffTestFunction hf φ : Point d → ℝ) = fun y => φ y * f y := rfl
  rw [he]
  change fderiv ℝ ((φ : Point d → ℝ) * f) x _ = _
  rw [fderiv_mul ((φ.contDiff.differentiable (by simp)) x)
    ((hf.differentiable (by simp)) x)]
  have hg : fderiv ℝ f x (EuclideanSpace.single i 1) = _root_.gradient f x i := by
    rw [← inner_gradient_left]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  simp only [add_apply, smul_apply, smul_eq_mul, hg]
  ring

theorem test_smul_l2_integrable (φ : 𝓓(Ω, ℝ)) (u : L2 Ω) :
    Integrable (fun x => φ x • u x) (volume.restrict (Ω : Set (Point d))) :=
  ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    φ.continuous φ.hasCompactSupport

theorem test_derivative_smul_l2_integrable (φ : 𝓓(Ω, ℝ)) (i : Fin d) (u : L2 Ω) :
    Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) • u x)
      (volume.restrict (Ω : Set (Point d))) :=
  ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (φ.hasCompactSupport.fderiv_apply ℝ _)

def spatialCutoffWeakGradient (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (u : L2 Ω) (g : GradientL2 Ω) : GradientL2 Ω :=
  WithLp.toLp 2 (fun i =>
    (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d))) (g i) +
      (spatialCutoffDerivativeSymbol hf hL i).operator
        (volume.restrict (Ω : Set (Point d))) u)

theorem spatialCutoff_isWeakGradient (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) {u : L2 Ω} {g : GradientL2 Ω} (hu : IsWeakGradient u g) :
    IsWeakGradient
      ((spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d))) u)
      (spatialCutoffWeakGradient hf hL u g) := by
  intro i φ
  let A := (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
  let B := (spatialCutoffDerivativeSymbol hf hL i).operator
    (volume.restrict (Ω : Set (Point d)))
  have h := hu i (cutoffTestFunction hf.smooth φ)
  have hleft :
      (∫ x in (Ω : Set (Point d)),
        fderiv ℝ (cutoffTestFunction hf.smooth φ) x (EuclideanSpace.single i 1) • u x) =
      (∫ x in (Ω : Set (Point d)),
        fderiv ℝ φ x (EuclideanSpace.single i 1) • (A u) x) +
      (∫ x in (Ω : Set (Point d)), φ x • (B u) x) := by
    rw [← integral_add (test_derivative_smul_l2_integrable φ i (A u))
      (test_smul_l2_integrable φ (B u))]
    apply integral_congr_ae
    filter_upwards [(spatialCutoffValueSymbol hf).operator_coeFn
      (volume.restrict (Ω : Set (Point d))) u,
      (spatialCutoffDerivativeSymbol hf hL i).operator_coeFn
        (volume.restrict (Ω : Set (Point d))) u] with x ha hb
    change (A u) x = (f x : ℂ) * u x at ha
    change (B u) x = (_root_.gradient f x i : ℂ) * u x at hb
    rw [cutoffTestFunction_derivative, ha, hb]
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hright :
      (∫ x in (Ω : Set (Point d)), cutoffTestFunction hf.smooth φ x • g i x) =
      ∫ x in (Ω : Set (Point d)), φ x • (A (g i)) x := by
    apply integral_congr_ae
    filter_upwards [(spatialCutoffValueSymbol hf).operator_coeFn
      (volume.restrict (Ω : Set (Point d))) (g i)] with x ha
    change (A (g i)) x = (f x : ℂ) * g i x at ha
    rw [cutoffTestFunction_apply, ha]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  have hgrad :
      (∫ x in (Ω : Set (Point d)), φ x • spatialCutoffWeakGradient hf hL u g i x) =
      (∫ x in (Ω : Set (Point d)), φ x • (A (g i)) x) +
      (∫ x in (Ω : Set (Point d)), φ x • (B u) x) := by
    rw [← integral_add (test_smul_l2_integrable φ (A (g i)))
      (test_smul_l2_integrable φ (B u))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (A (g i)) (B u)] with x hx
    change φ x • (A (g i) + B u) x = _
    rw [hx, Pi.add_apply, smul_add]
  change (∫ x in (Ω : Set (Point d)),
      fderiv ℝ φ x (EuclideanSpace.single i 1) • (A u) x) = _
  rw [hgrad]
  rw [hleft, hright] at h
  exact eq_neg_iff_add_eq_zero.mpr
    (by linear_combination h)

def spatialCutoffSobolevLinear (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) : Sobolev Ω →ₗ[ℂ] Sobolev Ω where
  toFun u := ⟨WithLp.toLp 2
    ((spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d))) (value Ω u),
      spatialCutoffWeakGradient hf hL (value Ω u) (gradient Ω u)),
        spatialCutoff_isWeakGradient hf hL u.property⟩
  map_add' u v := by
    apply value_injective Ω
    change (spatialCutoffValueSymbol hf).operator _ (value Ω (u + v)) = _
    simp only [map_add]
    rfl
  map_smul' c u := by
    apply value_injective Ω
    change (spatialCutoffValueSymbol hf).operator _ (value Ω (c • u)) = _
    simp only [map_smul, RingHom.id_apply]
    rfl

theorem spatialCutoffSobolevLinear_value (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (u : Sobolev Ω) :
    value Ω (spatialCutoffSobolevLinear hf hL u) =
      (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
        (value Ω u) := rfl

theorem spatialCutoffSobolevLinear_gradient (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (u : Sobolev Ω) (i : Fin d) :
    gradient Ω (spatialCutoffSobolevLinear hf hL u) i =
      (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
        (gradient Ω u i) +
      (spatialCutoffDerivativeSymbol hf hL i).operator
        (volume.restrict (Ω : Set (Point d))) (value Ω u) := rfl

end HighDimensionalNeumannPolya
