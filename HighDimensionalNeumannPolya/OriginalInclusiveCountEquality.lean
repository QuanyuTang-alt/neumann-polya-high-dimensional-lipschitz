module

public import HighDimensionalNeumannPolya.InclusiveBoundaryCounts

/-!
Either quantum or classical count may include its threshold equality.
For both original signed families the resulting actual integrated error
is unchanged. Quantum exceptional thresholds and scalar level fibers
are discharged; the density is arbitrary.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def boundaryCountSubspace (inclusive : Bool) (A : H →L[ℂ] H) : Submodule ℂ H :=
  if inclusive then inclusivePositiveSpectralSubspace A else positiveSpectralSubspace A

theorem boundaryCountSubspace_eq_of_not_mem_spectrum
    (inclusive : Bool) (A : H →L[ℂ] H) {Λ : ℂ} (hΛ : Λ ∉ spectrum ℂ A) :
    boundaryCountSubspace inclusive (A - Λ • 1) =
      positiveSpectralSubspace (A - Λ • 1) := by
  cases inclusive
  · rfl
  · exact inclusivePositiveSpectralSubspace_eq_of_not_mem_spectrum A hΛ

def scalarBoundaryCountWithInclusion (inclusive : Bool) (x Λ : ℝ) : ℝ :=
  if inclusive then scalarInclusiveBoundaryCount x Λ else scalarBoundaryCount x Λ

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ordinarySignedDensityCountErrorWithInclusion
    (quantumInclusive classicalInclusive : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ s in K, ρ s * (Module.finrank ℂ (boundaryCountSubspace quantumInclusive
    ((ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
      (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) -
    domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * ∫ ξ,
      scalarBoundaryCountWithInclusion classicalInclusive
        (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ

def centralSignedDensityCountErrorWithInclusion
    (quantumInclusive classicalInclusive : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ s in K, ρ s * (Module.finrank ℂ (boundaryCountSubspace quantumInclusive
    ((centralSignedAnalyticFamily Ω hfinite ε ha ht r
      (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) -
    domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * ∫ ξ,
      scalarBoundaryCountWithInclusion classicalInclusive
        (centralScalarBoundaryValue ε a t r b s ξ) Λ

theorem ordinarySignedDensityCountErrorWithInclusion_eq
    (quantumInclusive classicalInclusive : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a δ t l σ Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hΛ : 0 < Λ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    (hKsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val) :
    ordinarySignedDensityCountErrorWithInclusion quantumInclusive classicalInclusive
      Ω hfinite ε ha (hδ.trans_le hδt) l r j σ b hb hv Λ ρ K =
      ordinarySignedDensityCountError Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ b hb hv Λ ρ K := by
  have hreg := ordinarySignedAnalyticFamily_ae_real_not_mem_spectrum Ω hfinite ε
    ha hδ hδt hl hl₂ hΛ hε hεδ r hr j hσ (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
    (angularBoundedSymbol_real b hb hv)
    (angularBoundedSymbol_ordinary_support b hb hv j σ hang)
  have hq : (∫ s in K, ρ s * (Module.finrank ℂ (boundaryCountSubspace quantumInclusive
      ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) l r j σ
        (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) =
      ∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
        ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) l r j σ
          (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK] with s hs hmem
    rw [boundaryCountSubspace_eq_of_not_mem_spectrum quantumInclusive _
      (hs (abs_le.mp (hKsub s hmem)))]
  have hc : (∫ s in K, ρ s * ∫ ξ, scalarBoundaryCountWithInclusion classicalInclusive
      (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ) =
      ∫ s in K, ρ s * ∫ ξ,
        scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ := by
    cases classicalInclusive
    · rfl
    · exact ordinarySignedScalarBoundary_inclusive_integral_eq ε ha t l r j σ
        hb.continuous hΛ.ne' ρ K
  unfold ordinarySignedDensityCountErrorWithInclusion ordinarySignedDensityCountError
  rw [hq, hc]

theorem centralSignedDensityCountErrorWithInclusion_eq
    (quantumInclusive classicalInclusive : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (hΛ : 0 < Λ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K) (hKsub : K ⊆ Icc 0 2) :
    centralSignedDensityCountErrorWithInclusion quantumInclusive classicalInclusive
      Ω hfinite ε ha (hδ.trans_le hδt) r b hb hv Λ ρ K =
      centralSignedDensityCountError Ω hfinite ε ha (hδ.trans_le hδt) r b hb hv Λ ρ K := by
  have hreg := centralSignedAnalyticFamily_ae_real_not_mem_spectrum Ω hfinite ε hd
    ha hδ hδt hΛ hε r hr (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
    (angularBoundedSymbol_real b hb hv)
    (angularBoundedSymbol_central_support b hb hv hang)
  have hq : (∫ s in K, ρ s * (Module.finrank ℂ (boundaryCountSubspace quantumInclusive
      ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r
        (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) =
      ∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
        ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r
          (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK] with s hs hmem
    rw [boundaryCountSubspace_eq_of_not_mem_spectrum quantumInclusive _ (hs (hKsub hmem))]
  have hc : (∫ s in K, ρ s * ∫ ξ, scalarBoundaryCountWithInclusion classicalInclusive
      (centralScalarBoundaryValue ε a t r b s ξ) Λ) =
      ∫ s in K, ρ s * ∫ ξ,
        scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ := by
    cases classicalInclusive
    · rfl
    · exact centralSignedScalarBoundary_inclusive_integral_eq ε hd ha t r
        hb.continuous hang hΛ.ne' ρ K
  unfold centralSignedDensityCountErrorWithInclusion centralSignedDensityCountError
  rw [hq, hc]

end HighDimensionalNeumannPolya
