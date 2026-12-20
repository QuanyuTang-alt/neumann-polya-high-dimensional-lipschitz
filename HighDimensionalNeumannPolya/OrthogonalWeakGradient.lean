module

public import HighDimensionalNeumannPolya.SimilarityValues
public import HighDimensionalNeumannPolya.WeakSobolevCutoff

/-! Covariance of the distributional gradient, with no regularity
required of the boundary. -/

@[expose] public noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace ComplexConjugate
namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point Similarity)
variable {d : ℕ} {Ω : Opens (Point d)}

def coordVector (i : Fin d) : Point d := EuclideanSpace.single i 1

theorem coordVector_expansion (v : Point d) :
    ∑ j : Fin d, v j • coordVector j = v := by
  ext i
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) (∑ j : Fin d, v j • coordVector j) = v i
  rw [map_sum]
  simp [coordVector, PiLp.single_apply, apply_ite]

theorem weakGradient_direction (u : Sobolev Ω) (φ : 𝓓(Ω, ℝ)) (v : Point d) :
    (∫ x in (Ω : Set (Point d)), fderiv ℝ φ x v • value Ω u x) =
      -∑ j : Fin d, (v j : ℂ) * ⟪testLp φ, gradient Ω u j⟫_ℂ := by
  let F := fun (j : Fin d) (x : Point d) =>
    v j • (fderiv ℝ φ x (coordVector j) • value Ω u x)
  have he (x : Point d) : fderiv ℝ φ x v • value Ω u x = ∑ j : Fin d, F j x := by
    conv_lhs => rw [← coordVector_expansion v]
    simp only [map_sum, map_smul, Finset.sum_smul, smul_assoc, F]
  simp_rw [he]
  rw [integral_finsetSum (f := F) _ (fun j _ =>
    (test_derivative_smul_l2_integrable φ j (value Ω u)).smul (v j))]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold F coordVector
  rw [integral_smul, inner_testLp]
  have hw : (∫ x in (Ω : Set (Point d)),
      fderiv ℝ φ x (EuclideanSpace.single j 1) • value Ω u x) =
    -(∫ x in (Ω : Set (Point d)), φ x • gradient Ω u j x) := u.property j φ
  rw [hw, smul_neg, Complex.real_smul]

variable (S : Similarity d) (Ω : Opens (Point d))

theorem testLp_similarity (φ : 𝓓(Ω, ℝ)) :
    similarityL2Linear S Ω (testLp (similarityPushTest S Ω φ)) = testLp φ := by
  apply Lp.ext
  filter_upwards [similarityL2Linear_ae S Ω (testLp (similarityPushTest S Ω φ)),
    ae_similarity_pullback S Ω (testMemLp (similarityPushTest S Ω φ)).coeFn_toLp,
    (testMemLp φ).coeFn_toLp] with x hx hy hz
  unfold testLp at hx ⊢
  rw [hx, hy, hz, similarityPushTest_homeomorph]

def rotateGradient (u : Sobolev (S.imageDomain Ω)) : GradientL2 Ω :=
  WithLp.toLp 2 fun i => ∑ j : Fin d, (S.orthogonal (coordVector i) j : ℂ) •
    similarityL2Linear S Ω (gradient (S.imageDomain Ω) u j)

theorem weakGradient_rotate (hs : S.scale = 1) (u : Sobolev (S.imageDomain Ω)) :
    IsWeakGradient (similarityL2Linear S Ω (value _ u)) (rotateGradient S Ω u) := by
  intro i φ
  let ψ := similarityPushTest S Ω φ
  let v := S.orthogonal (coordVector i)
  let f := value (S.imageDomain Ω) u
  have he : (∫ x in (Ω : Set (Point d)), fderiv ℝ φ x (coordVector i) •
      similarityL2Linear S Ω f x) =
      ∫ y in (S.imageDomain Ω : Set (Point d)), fderiv ℝ ψ y v • f y := by
    have h := integral_similarity_pullback S Ω (fun y => fderiv ℝ ψ y v • f y)
    rw [hs, one_pow, inv_one, one_smul] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [similarityL2Linear_ae S Ω f] with x hx
    simp only [v, ψ, hx, fderiv_similarityPushTest, hs, inv_one, one_smul]
  change (∫ x in (Ω : Set (Point d)), fderiv ℝ φ x (coordVector i) •
    similarityL2Linear S Ω f x) = _
  rw [he, weakGradient_direction u ψ v, ← inner_testLp]
  change -(∑ j, (v j : ℂ) * ⟪testLp ψ, gradient _ u j⟫_ℂ) =
    -⟪testLp φ, ∑ j, (v j : ℂ) • similarityL2Linear S Ω (gradient _ u j)⟫_ℂ
  rw [inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, ← testLp_similarity S Ω φ, inner_similarityL2Linear, hs, one_pow,
    inv_one, one_smul]

end HighDimensionalNeumannPolya.ComplexNeumann
