module

public import HighDimensionalNeumannPolya.ShiftedOrdinaryDensityCountEstimate

/-!
The manuscript's literal integrated signed count errors. The imaginary
logarithmic boundary count has an extra pi factor; the identities below
remove it from both the quantum and classical integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ordinarySignedDensityCountError
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
    ((ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
      (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) -
    domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * ∫ ξ,
      scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ

def centralSignedDensityCountError
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
    ((centralSignedAnalyticFamily Ω hfinite ε ha ht r
      (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) -
    domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * ∫ ξ,
      scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ

theorem ordinarySignedDensityCountDifference_eq_pi_mul_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    ordinarySignedDensityCountDifference Ω hfinite ε ha ht l r j σ b hb hv Λ ρ K =
      Real.pi * ordinarySignedDensityCountError Ω hfinite ε ha ht l r j σ b hb hv Λ ρ K := by
  unfold ordinarySignedDensityCountDifference ordinarySignedDensityCountError
  have hq : (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
      ((ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
        (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) =
      Real.pi * ∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
        ((ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
          (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by ring
  have hc : (∫ s in K, ρ s * (Real.pi * ∫ ξ,
      scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ)) =
      Real.pi * ∫ s in K, ρ s * ∫ ξ,
        scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by ring
  rw [hq, hc]
  ring

theorem centralSignedDensityCountDifference_eq_pi_mul_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    centralSignedDensityCountDifference Ω hfinite ε ha ht r b hb hv Λ ρ K =
      Real.pi * centralSignedDensityCountError Ω hfinite ε ha ht r b hb hv Λ ρ K := by
  unfold centralSignedDensityCountDifference centralSignedDensityCountError
  have hq : (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
      ((centralSignedAnalyticFamily Ω hfinite ε ha ht r
        (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) =
      Real.pi * ∫ s in K, ρ s * (Module.finrank ℂ (positiveSpectralSubspace
        ((centralSignedAnalyticFamily Ω hfinite ε ha ht r
          (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by ring
  have hc : (∫ s in K, ρ s * (Real.pi * ∫ ξ,
      scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ)) =
      Real.pi * ∫ s in K, ρ s * ∫ ξ,
        scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by ring
  rw [hq, hc]
  ring

theorem abs_le_div_pi_of_pi_mul_bound {A B : ℝ} (h : |Real.pi * A| ≤ B) :
    |A| ≤ B / Real.pi := by
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  exact (le_div_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using h)

end HighDimensionalNeumannPolya
