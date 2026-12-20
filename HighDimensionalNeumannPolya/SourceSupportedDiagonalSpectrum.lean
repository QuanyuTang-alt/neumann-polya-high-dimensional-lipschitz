module

public import HighDimensionalNeumannPolya.RadialMaskedDiagonalFamilies
public import HighDimensionalNeumannPolya.DiagonalQuantumExceptionalSet
public import HighDimensionalNeumannPolya.DiagonalAnalyticLogHolomorphy

/-!
The whole diagonal spectrum for raw angular weights. The source
condition belongs to the fixed numerator, where the original and
spatial-cutoff numerators satisfy it exactly. The angular weight is
not required to vanish outside the radial source.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalAnalyticFamily_sourceSupported_resolvent
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {a δ t l x u σ Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    let A := (Λ⁻¹ : ℂ) • (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
      ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hright := sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource
  have heq := ordinaryDiagonalAnalyticFamily_radialMask_eq Z ε a t l r j σ
    hsource hright s v b ((x : ℂ) + Complex.I * u)
  have h := ordinaryDiagonalAnalyticFamily_shifted_resolvent Z hZ s v hv ε hδ hδt hl hl2
    hε hεδ r hr j hσ hx hu huε (radialMaskedSymbol ε a t b)
    (radialMaskedSymbol_source ε ha b) (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) (Λ := Λ)
  simpa only [heq] using h

theorem centralDiagonalAnalyticFamily_sourceSupported_resolvent
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t x u Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    let A := (Λ⁻¹ : ℂ) • (centralDiagonalAnalyticFamily Z s v ε t r b
      ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / u := by
  have hright := sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource
  have heq := centralDiagonalAnalyticFamily_radialMask_eq Z ε a t r
    hsource hright s v b ((x : ℂ) + Complex.I * u)
  have h := centralDiagonalAnalyticFamily_resolvent Z hZ s v hv ε hd hδ hδt hx hx2 hε
    hu hu2 r hr (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) (Λ := Λ)
  simpa only [heq] using h

theorem ordinaryDiagonalAnalyticFamily_sourceSupported_eigenvalue_im_neg
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {a δ t l x u σ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
      ((x : ℂ) + Complex.I * u)).operator f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  have heq := ordinaryDiagonalAnalyticFamily_radialMask_eq Z ε a t l r j σ hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource)
    s v b ((x : ℂ) + Complex.I * u)
  exact ordinaryDiagonalAnalyticFamily_shifted_eigenvalue_im_neg Z hZ s v hv ε hδ hδt hl hl2
    hε hεδ r hr j hσ hx hu huε (radialMaskedSymbol ε a t b)
    (radialMaskedSymbol_source ε ha b) (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) hf (by rwa [heq]) hz

theorem centralDiagonalAnalyticFamily_sourceSupported_eigenvalue_im_neg
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t x u : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    {z : ℂ} {f : FreeL2 d} (hf : f ≠ 0)
    (heigen : (centralDiagonalAnalyticFamily Z s v ε t r b
      ((x : ℂ) + Complex.I * u)).operator f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  have heq := centralDiagonalAnalyticFamily_radialMask_eq Z ε a t r hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource)
    s v b ((x : ℂ) + Complex.I * u)
  exact centralDiagonalAnalyticFamily_eigenvalue_im_neg Z hZ s v hv ε hd hδ hδt hx hx2
    hε hu hu2 r hr (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) hf (by rwa [heq]) hz

theorem ordinaryDiagonalAnalyticFamily_sourceSupported_exception_countable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {a δ t l σ Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    {x ∈ Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val) |
      (Λ : ℂ) ∈ spectrum ℂ (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
        (x : ℂ)).operator}.Countable := by
  have heq := ordinaryDiagonalAnalyticFamily_radialMask_eq Z ε a t l r j σ hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource) s v b
  have h := ordinaryDiagonalAnalyticFamily_real_spectralException_countable Z hZ s v hv ε
    hδ hδt hl hl2 hΛ hε hεδ r hr j hσ (radialMaskedSymbol ε a t b)
    (radialMaskedSymbol_source ε ha b) (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ))
  simpa only [heq] using h

theorem centralDiagonalAnalyticFamily_sourceSupported_exception_countable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    {x ∈ Icc (0 : ℝ) 2 | (Λ : ℂ) ∈ spectrum ℂ
      (centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator}.Countable := by
  have heq := centralDiagonalAnalyticFamily_radialMask_eq Z ε a t r hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource) s v b
  have h := centralDiagonalAnalyticFamily_real_spectralException_countable Z hZ s v hv ε hd
    hδ hδt hΛ hε r hr (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ))
  simpa only [heq] using h

theorem ordinaryDiagonalAnalyticFamily_sourceSupported_log_differentiable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {a δ t l x u σ Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (fun z => TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b z) Λ)
        ((x : ℂ) + Complex.I * u) := by
  have heq := ordinaryDiagonalAnalyticFamily_radialMask_eq Z ε a t l r j σ hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource) s v b
  have h := ordinaryDiagonalAnalyticFamily_shifted_log_differentiable Z hZ s v hv ε hδ hδt
    hl hl2 hΛ hε hεδ r hr j hσ hx hu huε (radialMaskedSymbol ε a t b)
    (radialMaskedSymbol_source ε ha b) (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ))
  simpa only [heq] using h

theorem centralDiagonalAnalyticFamily_sourceSupported_log_differentiable
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t x u Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    DifferentiableAt ℂ (fun z => TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z s v ε t r b z) Λ) ((x : ℂ) + Complex.I * u) := by
  have heq := centralDiagonalAnalyticFamily_radialMask_eq Z ε a t r hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hZ hsource) s v b
  have h := centralDiagonalAnalyticFamily_log_differentiable Z hZ s v hv ε hd hδ hδt hx hx2 hΛ
    hε hu hu2 r hr (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ))
  simpa only [heq] using h

end HighDimensionalNeumannPolya
