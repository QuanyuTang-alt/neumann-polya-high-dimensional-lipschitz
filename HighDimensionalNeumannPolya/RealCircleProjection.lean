module

public import HighDimensionalNeumannPolya.RealThresholdSpectralCircle
public import HighDimensionalNeumannPolya.CompactSpectralExtensionality
public import HighDimensionalNeumannPolya.NonpositiveSpectralEigenvectors
public import HighDimensionalNeumannPolya.NuclearUpperEigenbasis

/-!
The literal Riesz circle operator of a compact self-adjoint operator
is idempotent. A circle enclosing exactly the spectrum above a positive
threshold equals the orthogonal projection onto the actual upper
spectral subspace.
-/

@[expose] public noncomputable section

open Set Metric

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rieszCircleOperator_idempotent (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (A : H →L[ℂ] H) (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A) :
    rieszCircleOperator c hR A * rieszCircleOperator c hR A =
      rieszCircleOperator c hR A := by
  apply compactSelfAdjoint_operator_ext A hc hA
  intro μ v hev
  by_cases hv : v = 0
  · simp only [hv, map_zero]
  have hspec := operatorEigenvector_mem_spectrum A μ v hv hev
  have hn : μ ∉ sphere c R := fun hs => (spectrum.mem_iff.mp hspec) (hu μ hs)
  by_cases hi : μ ∈ ball c R
  · have h := rieszCircleOperator_apply_inside c hR A hu μ hi v hev
    change rieszCircleOperator c hR A (rieszCircleOperator c hR A v) =
      rieszCircleOperator c hR A v
    rw [h, h]
  · have ho : μ ∉ closedBall c R := by
      intro hm
      have hge := le_of_not_gt (fun h => hi (mem_ball.mpr h))
      exact hn (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hm) hge))
    have h := rieszCircleOperator_apply_outside c hR A hu μ ho v hev
    change rieszCircleOperator c hR A (rieszCircleOperator c hR A v) =
      rieszCircleOperator c hR A v
    rw [h, map_zero]

theorem rieszCircleOperator_commutes (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (A : H →L[ℂ] H) (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A) :
    A * rieszCircleOperator c hR A = rieszCircleOperator c hR A * A := by
  apply compactSelfAdjoint_operator_ext A hc hA
  intro μ v hev
  by_cases hv : v = 0
  · simp only [hv, map_zero]
  have hspec := operatorEigenvector_mem_spectrum A μ v hv hev
  have hn : μ ∉ sphere c R := fun hs => (spectrum.mem_iff.mp hspec) (hu μ hs)
  have hp := rieszCircleOperator_apply_eigenvector c hR A hu μ hn v hev
  change A (rieszCircleOperator c hR A v) = rieszCircleOperator c hR A (A v)
  rw [hev, map_smul, hp, map_smul, hev, smul_smul, smul_smul, mul_comm]

theorem rieszCircleOperator_eq_upperProjection (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (A : H →L[ℂ] H) (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (Λ : ℝ) (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A)
    (hinside : ∀ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ A →
      ((μ : ℂ) ∈ ball c R ↔ Λ < μ)) :
    rieszCircleOperator c hR A =
      (positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection := by
  apply compactSelfAdjoint_operator_ext A hc hA
  intro μ v hev
  by_cases hv : v = 0
  · simp only [hv, map_zero]
  have hspec := operatorEigenvector_mem_spectrum A μ v hv hev
  have hre : μ = (μ.re : ℂ) :=
    IsSelfAdjoint.mem_spectrum_eq_re (A := H →L[ℂ] H) hA hspec
  have hs : (μ.re : ℂ) ∈ spectrum ℂ A := hre ▸ hspec
  have hev' : A v = (μ.re : ℂ) • v := hre ▸ hev
  by_cases hi : Λ < μ.re
  · rw [rieszCircleOperator_apply_inside c hR A hu μ
      (hre ▸ (hinside μ.re hs).mpr hi) v hev]
    exact ((positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection_eq_self_iff.mpr
      (positiveThresholdSpectralSubspace_eigenvector_mem A hA hi hev')).symm
  · have hn : μ ∉ sphere c R := fun hm => (spectrum.mem_iff.mp hspec) (hu μ hm)
    have ho : μ ∉ closedBall c R := by
      intro hm
      have hni : μ ∉ ball c R := fun hi' => hi ((hinside μ.re hs).mp (hre ▸ hi'))
      have hge := le_of_not_gt (fun h => hni (mem_ball.mpr h))
      exact hn (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hm) hge))
    rw [rieszCircleOperator_apply_outside c hR A hu μ ho v hev]
    exact ((positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection_apply_eq_zero_iff.mpr
      (positiveThresholdSpectralSubspace_eigenvector_orthogonal A hA
        (le_of_not_gt hi) hev')).symm

end HighDimensionalNeumannPolya
