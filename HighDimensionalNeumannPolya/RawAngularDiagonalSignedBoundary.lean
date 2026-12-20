module

public import HighDimensionalNeumannPolya.DiagonalSignedAlmostAnalyticBoundary
public import HighDimensionalNeumannPolya.SourceSupportedDiagonalIdentification

/-!
Removing the angular source condition from actual signed logarithmic
boundaries. The entire quantum and classical families are preserved by
the mask. This transfer uses smoothness, never a bound for its derivative.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryLocalizedAnalyticFamily_operator_congr (ε : ℝ≥0) (t l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (b c : BoundedSymbol (Point d))
    (h : b.operator volume = c.operator volume) (z : ℂ) :
    ordinaryLocalizedAnalyticFamily ε t l r j σ b z =
      ordinaryLocalizedAnalyticFamily ε t l r j σ c z := by
  change b.operator volume * _ = c.operator volume * _
  rw [h]

theorem centralLocalizedAnalyticFamily_operator_congr (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (b c : BoundedSymbol (Point d))
    (h : b.operator volume = c.operator volume) (z : ℂ) :
    centralLocalizedAnalyticFamily ε t r b z =
      centralLocalizedAnalyticFamily ε t r c z := by
  change b.operator volume * _ = c.operator volume * _
  rw [h]

theorem signedScalarAnalyticNumerator_sourceMasked (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (b : Point d → ℝ) (ξ : Point d) :
    signedScalarAnalyticNumerator ε a t (sourceMaskedAngularWeight ε a t b) ξ =
      signedScalarAnalyticNumerator ε a t b ξ := by
  unfold signedScalarAnalyticNumerator sourceMaskedAngularWeight
  rw [mul_pow, mul_comm (_ ^ 2) (b _ ^ 2), mul_assoc,
    physicalSignedScalarNumerator_radialMask ε ha]

theorem ordinaryDiagonalAnalyticFamily_sourceMaskedAngular_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0) (a t l : ℝ)
    (hleft : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hright : Z.operator * (radialSourceMaskSymbol ε a t).operator volume = Z.operator)
    (r : Point d) (j : Fin d) (σ : ℝ) (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (z : ℂ) :
    ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ
      (angularBoundedSymbol (sourceMaskedAngularWeight ε a t b)
        (sourceMaskedAngularWeight_contDiff ε a t hb)
        (sourceMaskedAngularWeight_abs_le ε a t hv)) z =
      ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ (angularBoundedSymbol b hb hv) z := by
  have heq : ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ
      (angularBoundedSymbol (sourceMaskedAngularWeight ε a t b)
        (sourceMaskedAngularWeight_contDiff ε a t hb)
        (sourceMaskedAngularWeight_abs_le ε a t hv)) z =
      ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ
        (radialMaskedSymbol ε a t (angularBoundedSymbol b hb hv)) z := by
    apply TraceOperator.ext
    simp only [ordinaryDiagonalAnalyticFamily, TraceOperator.localizedSandwich_operator]
    rw [ordinaryLocalizedAnalyticFamily_operator_congr ε t l r j σ _ _
      (angularBoundedSymbol_sourceMasked_eq ε a t b hb hv)]
  rw [heq]
  exact ordinaryDiagonalAnalyticFamily_radialMask_eq Z ε a t l r j σ
    hleft hright s v (angularBoundedSymbol b hb hv) z

theorem centralDiagonalAnalyticFamily_sourceMaskedAngular_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0) (a t : ℝ)
    (hleft : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hright : Z.operator * (radialSourceMaskSymbol ε a t).operator volume = Z.operator)
    (r : Point d) (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (z : ℂ) :
    centralDiagonalAnalyticFamily Z s v ε t r
      (angularBoundedSymbol (sourceMaskedAngularWeight ε a t b)
        (sourceMaskedAngularWeight_contDiff ε a t hb)
        (sourceMaskedAngularWeight_abs_le ε a t hv)) z =
      centralDiagonalAnalyticFamily Z s v ε t r (angularBoundedSymbol b hb hv) z := by
  have heq : centralDiagonalAnalyticFamily Z s v ε t r
      (angularBoundedSymbol (sourceMaskedAngularWeight ε a t b)
        (sourceMaskedAngularWeight_contDiff ε a t hb)
        (sourceMaskedAngularWeight_abs_le ε a t hv)) z =
      centralDiagonalAnalyticFamily Z s v ε t r
        (radialMaskedSymbol ε a t (angularBoundedSymbol b hb hv)) z := by
    apply TraceOperator.ext
    simp only [centralDiagonalAnalyticFamily, TraceOperator.localizedSandwich_operator]
    rw [centralLocalizedAnalyticFamily_operator_congr ε t r _ _
      (angularBoundedSymbol_sourceMasked_eq ε a t b hb hv)]
  rw [heq]
  exact centralDiagonalAnalyticFamily_radialMask_eq Z ε a t r
    hleft hright s v (angularBoundedSymbol b hb hv) z

theorem ordinaryDiagonalSignedLogAnalyticDifference_sourceMasked_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) (z : ℂ) :
    ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha ht s v l r j σ
      (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
      (sourceMaskedAngularWeight_abs_le ε a t hv) Λ z =
      ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha ht s v l r j σ
        b hb hv Λ z := by
  unfold ordinaryDiagonalSignedLogAnalyticDifference
  rw [ordinaryDiagonalAnalyticFamily_sourceMaskedAngular_eq
    (originalSignedTraceNumerator Ω hfinite ε ha ht) s v ε a t l
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
    (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht) r j σ b hb hv z]
  simp only [ordinarySignedScalarAnalyticFamily, signedScalarAnalyticFamily,
    signedScalarAnalyticNumerator_sourceMasked ε ha]

theorem centralDiagonalSignedLogAnalyticDifference_sourceMasked_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) (z : ℂ) :
    centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha ht s v r
      (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
      (sourceMaskedAngularWeight_abs_le ε a t hv) Λ z =
      centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha ht s v r b hb hv Λ z := by
  unfold centralDiagonalSignedLogAnalyticDifference
  rw [centralDiagonalAnalyticFamily_sourceMaskedAngular_eq
    (originalSignedTraceNumerator Ω hfinite ε ha ht) s v ε a t
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
    (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht) r b hb hv z]
  simp only [centralSignedScalarAnalyticFamily, signedScalarAnalyticFamily,
    signedScalarAnalyticNumerator_sourceMasked ε ha]

theorem ordinaryDiagonalSignedDensityCountDifference_sourceMasked_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v l r j σ
      (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
      (sourceMaskedAngularWeight_abs_le ε a t hv) Λ ρ K =
      ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v l r j σ
        b hb hv Λ ρ K := by
  unfold ordinaryDiagonalSignedDensityCountDifference
  simp only [ordinaryScalarBoundaryValue_sourceMasked ε ha]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    congrArg (fun Z : TraceOperator (FreeL2 d) (FreeL2 d) =>
      ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
        (Z.operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))
      (ordinaryDiagonalAnalyticFamily_sourceMaskedAngular_eq
        (originalSignedTraceNumerator Ω hfinite ε ha ht) s v ε a t l
        (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
        (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht) r j σ b hb hv (x : ℂ))

theorem centralDiagonalSignedDensityCountDifference_sourceMasked_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    centralDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v r
      (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
      (sourceMaskedAngularWeight_abs_le ε a t hv) Λ ρ K =
      centralDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v r b hb hv Λ ρ K := by
  unfold centralDiagonalSignedDensityCountDifference
  simp only [centralScalarBoundaryValue_sourceMasked ε ha]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    congrArg (fun Z : TraceOperator (FreeL2 d) (FreeL2 d) =>
      ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
        (Z.operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))
      (centralDiagonalAnalyticFamily_sourceMaskedAngular_eq
        (originalSignedTraceNumerator Ω hfinite ε ha ht) s v ε a t
        (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)
        (originalNumerator_mul_radialSourceMaskSymbol Ω ε ha ht) r b hb hv (x : ℂ))

theorem ordinaryDiagonalSignedLogAnalyticDifference_rawAngular_differentiable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t l x u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    DifferentiableAt ℂ (ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hv Λ) ((x : ℂ) + Complex.I * u) := by
  have hh := ordinaryDiagonalSignedLogAnalyticDifference_shifted_differentiable Ω hfinite ε
    ha hδ hδt s v hvreal hl hl2 hΛ hε hεδ r hr j hσ hx hu huε
    (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
    (sourceMaskedAngularWeight_abs_le ε a t hv) (sourceMaskedAngularWeight_source ε ha b)
    (fun y hy => hang y (sourceMaskedAngularWeight_ne_zero hy))
  have heq : ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s v l r j σ (sourceMaskedAngularWeight ε a t b)
      (sourceMaskedAngularWeight_contDiff ε a t hb)
      (sourceMaskedAngularWeight_abs_le ε a t hv) Λ =
      ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b hb hv Λ := funext fun z =>
    ordinaryDiagonalSignedLogAnalyticDifference_sourceMasked_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hv Λ z
  rwa [heq] at hh

theorem centralDiagonalSignedLogAnalyticDifference_rawAngular_differentiable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) (hd : 0 < d) {a δ t x u Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hx : 0 ≤ x) (hx2 : x ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    DifferentiableAt ℂ (centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hv Λ) ((x : ℂ) + Complex.I * u) := by
  have hh := centralDiagonalSignedLogAnalyticDifference_differentiable Ω hfinite ε hd
    ha hδ hδt s v hvreal hx hx2 hΛ hε hu hu2 r hr
    (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
    (sourceMaskedAngularWeight_abs_le ε a t hv) (sourceMaskedAngularWeight_source ε ha b)
    (fun y hy => hang y (sourceMaskedAngularWeight_ne_zero hy))
  have heq : centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s v r (sourceMaskedAngularWeight ε a t b)
      (sourceMaskedAngularWeight_contDiff ε a t hb)
      (sourceMaskedAngularWeight_abs_le ε a t hv) Λ =
      centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v r b hb hv Λ := funext fun z =>
    centralDiagonalSignedLogAnalyticDifference_sourceMasked_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hv Λ z
  rwa [heq] at hh

theorem ordinaryDiagonalSignedLogAnalyticDifference_rawAngular_almostAnalytic_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hΛ : 0 < Λ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val)
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ w ∈ Icc (0 : ℝ) R, χ w = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s v l r j σ b hb hv Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b hb hv Λ ρ K)) := by
  have hh := ordinaryDiagonalSignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε
    ha hδ hδt s v hvreal hl hl2 hεpos hε hεδ r hr j hσ hΛ
    (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
    (sourceMaskedAngularWeight_abs_le ε a t hv) (sourceMaskedAngularWeight_source ε ha b)
    (fun y hy => hang y (sourceMaskedAngularWeight_ne_zero hy)) hK hKsub hρ hχ hU hR N hcut
  simpa only [ordinaryDiagonalSignedLogAnalyticDifference_sourceMasked_eq Ω hfinite ε ha
    (hδ.trans_le hδt) s v l r j σ b hb hv Λ,
    ordinaryDiagonalSignedDensityCountDifference_sourceMasked_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hv Λ ρ K] using hh

theorem centralDiagonalSignedLogAnalyticDifference_rawAngular_almostAnalytic_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (hΛ : 0 < Λ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ w ∈ Icc (0 : ℝ) R, χ w = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s v r b hb hv Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (centralDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v r b hb hv Λ ρ K)) := by
  have hh := centralDiagonalSignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε hd
    ha hδ hδt s v hvreal hε r hr hΛ
    (sourceMaskedAngularWeight ε a t b) (sourceMaskedAngularWeight_contDiff ε a t hb)
    (sourceMaskedAngularWeight_abs_le ε a t hv) (sourceMaskedAngularWeight_source ε ha b)
    (fun y hy => hang y (sourceMaskedAngularWeight_ne_zero hy)) hK hKsub hρ hχ hU hR N hcut
  simpa only [centralDiagonalSignedLogAnalyticDifference_sourceMasked_eq Ω hfinite ε ha
    (hδ.trans_le hδt) s v r b hb hv Λ,
    centralDiagonalSignedDensityCountDifference_sourceMasked_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hv Λ ρ K] using hh

end HighDimensionalNeumannPolya
