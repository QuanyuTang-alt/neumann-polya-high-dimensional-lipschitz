module

public import HighDimensionalNeumannPolya.DiagonalSignedCountNormalization
public import HighDimensionalNeumannPolya.DiagonalCutoffLogDifferenceDensityBoundary

/-!
The actual cutoff whole-sum quantum-minus-classical counts are the
sum of the actual cutoff-minus-base and base-minus-classical counts.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def ordinaryDiagonalCutoffClassicalDensityCountDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((ordinaryDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
      s v ε t l r j σ (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
        (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
    domainVolume (Ω : Set (Point d)) * ∫ x in K, ρ x * (Real.pi * ∫ ξ,
      scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b x ξ) Λ)

def centralDiagonalCutoffClassicalDensityCountDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((centralDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
      s v ε t r (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
        (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
    domainVolume (Ω : Set (Point d)) * ∫ x in K, ρ x * (Real.pi * ∫ ξ,
      scalarBoundaryCount (centralScalarBoundaryValue ε a t r b x ξ) Λ)

theorem ordinaryDiagonalCutoffClassicalDensityCountDifference_eq_sum
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    ordinaryDiagonalCutoffClassicalDensityCountDifference hf hL hfinite ε ha ht
      s v l r j σ b hb hv Λ ρ K =
      ordinaryDiagonalCutoffDensityCountDifference hf hL hfinite ε ha ht s v l r j σ
        (angularBoundedSymbol b hb hv) Λ ρ K +
      ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v l r j σ
        b hb hv Λ ρ K := by
  unfold ordinaryDiagonalCutoffClassicalDensityCountDifference
    ordinaryDiagonalCutoffDensityCountDifference ordinaryDiagonalSignedDensityCountDifference
  ring

theorem centralDiagonalCutoffClassicalDensityCountDifference_eq_sum
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    centralDiagonalCutoffClassicalDensityCountDifference hf hL hfinite ε ha ht
      s v r b hb hv Λ ρ K =
      centralDiagonalCutoffDensityCountDifference hf hL hfinite ε ha ht s v r
        (angularBoundedSymbol b hb hv) Λ ρ K +
      centralDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v r b hb hv Λ ρ K := by
  unfold centralDiagonalCutoffClassicalDensityCountDifference
    centralDiagonalCutoffDensityCountDifference centralDiagonalSignedDensityCountDifference
  ring

end HighDimensionalNeumannPolya
