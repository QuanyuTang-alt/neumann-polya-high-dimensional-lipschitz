module

public import HighDimensionalNeumannPolya.DensityCountNormalization

/-!
Inclusive quantum spectral subspaces include the threshold kernel.
They agree with the strict subspaces at regular thresholds. The actual
classical inclusive counts agree almost everywhere after active-parameter
averaging, using the proved finite scalar level fibers.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def inclusivePositiveSpectralSubspace (A : H →L[ℂ] H) : Submodule ℂ H :=
  positiveSpectralSubspace A ⊔ A.ker

omit [CompleteSpace H] in
theorem continuousLinearMap_ker_eq_bot_of_isUnit
    (A : H →L[ℂ] H) (hA : IsUnit A) : A.ker = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  obtain ⟨u, rfl⟩ := hA
  have hz : (u : H →L[ℂ] H) x = 0 := hx
  have h : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u : H →L[ℂ] H) x) = 0 := by
    rw [hz, map_zero]
  simpa only [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    using h

theorem inclusivePositiveSpectralSubspace_eq_of_not_mem_spectrum
    (A : H →L[ℂ] H) {Λ : ℂ} (hΛ : Λ ∉ spectrum ℂ A) :
    inclusivePositiveSpectralSubspace (A - Λ • 1) =
      positiveSpectralSubspace (A - Λ • 1) := by
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) Λ - A) := by
    exact not_not.mp (fun h => hΛ (spectrum.mem_iff.mpr h))
  have hneg : IsUnit (A - Λ • 1) := by
    simpa only [neg_sub, Algebra.algebraMap_eq_smul_one] using hu.neg
  rw [inclusivePositiveSpectralSubspace,
    continuousLinearMap_ker_eq_bot_of_isUnit _ hneg, sup_bot_eq]

def scalarInclusiveBoundaryCount (x Λ : ℝ) : ℝ := if Λ ≤ x then 1 else 0

theorem scalarInclusiveBoundaryCount_eq_of_ne {x Λ : ℝ} (h : x ≠ Λ) :
    scalarInclusiveBoundaryCount x Λ = scalarBoundaryCount x Λ := by
  simp only [scalarInclusiveBoundaryCount, scalarBoundaryCount,
    le_iff_lt_or_eq, Ne.symm h, or_false]

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedScalarBoundary_ae_inclusive_eq (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    {b : Point d → ℝ} (hb : Continuous b) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∀ᵐ s : ℝ ∂volume, ∀ᵐ ξ : Point d ∂volume,
      scalarInclusiveBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ =
        scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ := by
  filter_upwards [ordinarySignedScalarAnalyticFamily_ae_level_ne ε ha t l r j σ hb hΛ]
    with s hs
  filter_upwards [hs] with ξ hξ
  apply scalarInclusiveBoundaryCount_eq_of_ne
  intro he
  apply hξ
  rw [ordinarySignedScalarAnalyticFamily_real, he]

theorem centralSignedScalarBoundary_ae_inclusive_eq (ε : ℝ≥0) (hd : 0 < d)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (r : Point d)
    {b : Point d → ℝ} (hb : Continuous b)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∀ᵐ s : ℝ ∂volume, ∀ᵐ ξ : Point d ∂volume,
      scalarInclusiveBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ =
        scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ := by
  filter_upwards [centralSignedScalarAnalyticFamily_ae_level_ne ε hd ha t r hb hang hΛ]
    with s hs
  filter_upwards [hs] with ξ hξ
  apply scalarInclusiveBoundaryCount_eq_of_ne
  intro he
  apply hξ
  rw [centralSignedScalarAnalyticFamily_real, he]

theorem ordinarySignedScalarBoundary_inclusive_integral_eq (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    {b : Point d → ℝ} (hb : Continuous b) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (ρ : ℝ → ℝ) (K : Set ℝ) :
    (∫ s in K, ρ s * ∫ ξ,
      scalarInclusiveBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ) =
      ∫ s in K, ρ s * ∫ ξ,
        scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (ordinarySignedScalarBoundary_ae_inclusive_eq ε ha t l r j σ hb hΛ)] with s hs
  rw [integral_congr_ae hs]

theorem centralSignedScalarBoundary_inclusive_integral_eq (ε : ℝ≥0) (hd : 0 < d)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (r : Point d)
    {b : Point d → ℝ} (hb : Continuous b)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {Λ : ℝ} (hΛ : Λ ≠ 0) (ρ : ℝ → ℝ) (K : Set ℝ) :
    (∫ s in K, ρ s * ∫ ξ,
      scalarInclusiveBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ) =
      ∫ s in K, ρ s * ∫ ξ,
        scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (centralSignedScalarBoundary_ae_inclusive_eq ε hd ha t r hb hang hΛ)] with s hs
  rw [integral_congr_ae hs]

end HighDimensionalNeumannPolya
