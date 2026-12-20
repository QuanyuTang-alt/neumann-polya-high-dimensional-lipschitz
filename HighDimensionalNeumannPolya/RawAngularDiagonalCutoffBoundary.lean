module

public import HighDimensionalNeumannPolya.DiagonalCutoffAlmostAnalyticBoundary
public import HighDimensionalNeumannPolya.SourceSupportedCutoffInterpolation

/-! Actual whole cutoff logarithms and count boundaries for raw angular symbols. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem ordinaryDiagonalCutoffLogAnalyticDifference_rawAngular_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t l x u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d)) (Λ : ℝ) :
    let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hx hu huε).operator volume
    ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v l r j σ b Λ ((x : ℂ) + Complex.I * u) =
        diagonalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) s v w Λ := by
  let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
    r hr j hσ hx hu huε).operator volume
  have hTf := (diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
    (hδ.trans_le hδt) s v w 0).2.2
  have he₁ : ordinaryDiagonalAnalyticFamily
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        s v ε t l r j σ b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w +
        diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w +
          diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [ordinaryDiagonalAnalyticFamily_sourceSupported_eq
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt)) s v ε ha
      (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha (hδ.trans_le hδt))
      (cutoffNumerator_mul_radialSourceMaskSymbol hf hL ε ha (hδ.trans_le hδt))
      hδ hδt hl hε hεδ r hr j hσ hx hu huε b]
    exact hTf.symm
  have he₀ : ordinaryDiagonalAnalyticFamily
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        s v ε t l r j σ b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [ordinaryDiagonalAnalyticFamily_sourceSupported_eq
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)) s v ε ha
      (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
      (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha (hδ.trans_le hδt))
      hδ hδt hl hε hεδ r hr j hσ hx hu huε b]
    rfl
  unfold ordinaryDiagonalCutoffLogAnalyticDifference diagonalCutoffTraceLogDifference
  rw [he₁, he₀]

theorem centralDiagonalCutoffLogAnalyticDifference_rawAngular_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) (Λ : ℝ) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hx r hr u).operator volume
    centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v r b Λ ((x : ℂ) + Complex.I * u) =
        diagonalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) s v w Λ := by
  let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hx r hr u).operator volume
  have hTf := (diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
    (hδ.trans_le hδt) s v w 0).2.2
  have he₁ : centralDiagonalAnalyticFamily
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        s v ε t r b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w +
        diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w +
          diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [centralDiagonalAnalyticFamily_sourceSupported_eq
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt)) s v ε ha
      (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha (hδ.trans_le hδt))
      (cutoffNumerator_mul_radialSourceMaskSymbol hf hL ε ha (hδ.trans_le hδt))
      hδ hδt hx r hr b u]
    exact hTf.symm
  have he₀ : centralDiagonalAnalyticFamily
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        s v ε t r b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [centralDiagonalAnalyticFamily_sourceSupported_eq
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)) s v ε ha
      (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
      (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha (hδ.trans_le hδt))
      hδ hδt hx r hr b u]
    rfl
  unfold centralDiagonalCutoffLogAnalyticDifference diagonalCutoffTraceLogDifference
  rw [he₁, he₀]

theorem ordinaryDiagonalCutoffLogAnalyticDifference_radialMasked_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d))
    (Λ : ℝ) (z : ℂ) :
    ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha ht s v l r j σ
      (radialMaskedSymbol ε a t b) Λ z =
      ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha ht s v l r j σ b Λ z := by
  unfold ordinaryDiagonalCutoffLogAnalyticDifference
  rw [ordinaryDiagonalAnalyticFamily_radialMask_eq
    (originalCutoffTraceNumerator hf hL hfinite ε ha ht) ε a t l r j σ
    (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha ht)
    (cutoffNumerator_mul_radialSourceMaskSymbol hf hL ε ha ht),
    ordinaryDiagonalAnalyticFamily_radialMask_eq
    (originalSignedTraceNumerator Ω hfinite ε ha ht) ε a t l r j σ
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
    (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht)]

theorem centralDiagonalCutoffLogAnalyticDifference_radialMasked_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (b : BoundedSymbol (Point d)) (Λ : ℝ) (z : ℂ) :
    centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha ht s v r
      (radialMaskedSymbol ε a t b) Λ z =
      centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha ht s v r b Λ z := by
  unfold centralDiagonalCutoffLogAnalyticDifference
  rw [centralDiagonalAnalyticFamily_radialMask_eq
    (originalCutoffTraceNumerator hf hL hfinite ε ha ht) ε a t r
    (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha ht)
    (cutoffNumerator_mul_radialSourceMaskSymbol hf hL ε ha ht),
    centralDiagonalAnalyticFamily_radialMask_eq
    (originalSignedTraceNumerator Ω hfinite ε ha ht) ε a t r
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
    (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht)]

theorem ordinaryDiagonalCutoffDensityCountDifference_radialMasked_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d))
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    ordinaryDiagonalCutoffDensityCountDifference hf hL hfinite ε ha ht s v l r j σ
      (radialMaskedSymbol ε a t b) Λ ρ K =
      ordinaryDiagonalCutoffDensityCountDifference hf hL hfinite ε ha ht s v l r j σ b Λ ρ K := by
  unfold ordinaryDiagonalCutoffDensityCountDifference
  congr 1 <;> apply integral_congr_ae
  · exact Filter.Eventually.of_forall fun x =>
      congrArg (fun Z : TraceOperator (FreeL2 d) (FreeL2 d) =>
        ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
          (Z.operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))
        (ordinaryDiagonalAnalyticFamily_radialMask_eq
          (originalCutoffTraceNumerator hf hL hfinite ε ha ht) ε a t l r j σ
          (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha ht)
          (cutoffNumerator_mul_radialSourceMaskSymbol hf hL ε ha ht) s v b (x : ℂ))
  · exact Filter.Eventually.of_forall fun x =>
      congrArg (fun Z : TraceOperator (FreeL2 d) (FreeL2 d) =>
        ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
          (Z.operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))
        (ordinaryDiagonalAnalyticFamily_radialMask_eq
          (originalSignedTraceNumerator Ω hfinite ε ha ht) ε a t l r j σ
          (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
          (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht) s v b (x : ℂ))

theorem centralDiagonalCutoffDensityCountDifference_radialMasked_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (b : BoundedSymbol (Point d)) (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    centralDiagonalCutoffDensityCountDifference hf hL hfinite ε ha ht s v r
      (radialMaskedSymbol ε a t b) Λ ρ K =
      centralDiagonalCutoffDensityCountDifference hf hL hfinite ε ha ht s v r b Λ ρ K := by
  unfold centralDiagonalCutoffDensityCountDifference
  congr 1 <;> apply integral_congr_ae
  · exact Filter.Eventually.of_forall fun x =>
      congrArg (fun Z : TraceOperator (FreeL2 d) (FreeL2 d) =>
        ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
          (Z.operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))
        (centralDiagonalAnalyticFamily_radialMask_eq
          (originalCutoffTraceNumerator hf hL hfinite ε ha ht) ε a t r
          (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha ht)
          (cutoffNumerator_mul_radialSourceMaskSymbol hf hL ε ha ht) s v b (x : ℂ))
  · exact Filter.Eventually.of_forall fun x =>
      congrArg (fun Z : TraceOperator (FreeL2 d) (FreeL2 d) =>
        ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
          (Z.operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))
        (centralDiagonalAnalyticFamily_radialMask_eq
          (originalSignedTraceNumerator Ω hfinite ε ha ht) ε a t r
          (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
          (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht) s v b (x : ℂ))

theorem ordinaryDiagonalCutoffLogAnalyticDifference_rawAngular_differentiable
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t l x u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b Λ) ((x : ℂ) + Complex.I * u) := by
  have hh := ordinaryDiagonalCutoffLogAnalyticDifference_shifted_differentiable hf hL hfinite ε
    ha hδ hδt hl hl2 hΛ hε hεδ s v hv r hr j hσ hx hu huε
    (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ))
  have heq : ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v l r j σ (radialMaskedSymbol ε a t b) Λ =
      ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b Λ := funext fun z =>
    ordinaryDiagonalCutoffLogAnalyticDifference_radialMasked_eq hf hL hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b Λ z
  rwa [heq] at hh

theorem centralDiagonalCutoffLogAnalyticDifference_rawAngular_differentiable
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t x u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hx : 0 ≤ x) (hx2 : x ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    DifferentiableAt ℂ (centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha
      (hδ.trans_le hδt) s v r b Λ) ((x : ℂ) + Complex.I * u) := by
  have hh := centralDiagonalCutoffLogAnalyticDifference_differentiable hf hL hfinite ε hd
    ha hδ hδt hx hx2 hΛ hε hu hu2 s v hv r hr
    (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ))
  have heq : centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v r (radialMaskedSymbol ε a t b) Λ =
      centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v r b Λ := funext fun z =>
    centralDiagonalCutoffLogAnalyticDifference_radialMasked_eq hf hL hfinite ε ha
      (hδ.trans_le hδt) s v r b Λ z
  rwa [heq] at hh

theorem ordinaryDiagonalCutoffLogAnalyticDifference_rawAngular_almostAnalytic_boundary
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val)
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
          s v l r j σ b Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (ordinaryDiagonalCutoffDensityCountDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b Λ ρ K)) := by
  have hh := ordinaryDiagonalCutoffLogAnalyticDifference_almostAnalytic_boundary hf hL hfinite ε
    ha hδ hδt hl hl2 hεpos hε hεδ s v hv r hr j hσ
    (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) hΛ hK hKsub hρ hχ hU hR N hcut
  simpa only [ordinaryDiagonalCutoffLogAnalyticDifference_radialMasked_eq,
    ordinaryDiagonalCutoffDensityCountDifference_radialMasked_eq] using hh

theorem centralDiagonalCutoffLogAnalyticDifference_rawAngular_almostAnalytic_boundary
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
          s v r b Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (centralDiagonalCutoffDensityCountDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v r b Λ ρ K)) := by
  have hh := centralDiagonalCutoffLogAnalyticDifference_almostAnalytic_boundary hf hL hfinite ε hd
    ha hδ hδt hε s v hv r hr (radialMaskedSymbol ε a t b)
    (radialMaskedSymbol_source ε ha b) (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) hΛ hK hKsub hρ hχ hU hR N hcut
  simpa only [centralDiagonalCutoffLogAnalyticDifference_radialMasked_eq,
    centralDiagonalCutoffDensityCountDifference_radialMasked_eq] using hh

end HighDimensionalNeumannPolya
