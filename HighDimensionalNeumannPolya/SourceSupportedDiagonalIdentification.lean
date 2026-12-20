module

public import HighDimensionalNeumannPolya.SourceSupportedDiagonalSpectrum
public import HighDimensionalNeumannPolya.ShiftedCutoffSourceParameters

/-!
The source mask can be removed after identifying the full inverse-root
sandwich. Consequently all three weighted resolvent bounds apply to raw
angular weights and a supported self-adjoint numerator. No derivative
of the source mask enters these statements.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem radialMaskedSymbol_sandwich_eq (ε : ℝ≥0) (a t : ℝ)
    (b q : BoundedSymbol (Point d)) (K : FreeL2 d →L[ℂ] FreeL2 d)
    (hleft : (radialSourceMaskSymbol ε a t).operator volume * K = K)
    (hright : K * (radialSourceMaskSymbol ε a t).operator volume = K) :
    ((radialMaskedSymbol ε a t b).operator volume * q.operator volume) * K *
        ((radialMaskedSymbol ε a t b).operator volume * q.operator volume) =
      (b.operator volume * q.operator volume) * K *
        (b.operator volume * q.operator volume) := by
  let M := radialSourceMaskSymbol (d := d) ε a t
  have hc : Commute (M.operator volume) (b.operator volume * q.operator volume) :=
    Commute.mul_right (boundedSymbol_operator_mul_comm volume M b)
      (boundedSymbol_operator_mul_comm volume M q)
  rw [radialMaskedSymbol, boundedSymbolMul_operator,
    mul_assoc (M.operator volume) (b.operator volume) (q.operator volume)]
  exact sourceMasked_sandwich_eq _ _ _ hc hleft hright

theorem ordinaryDiagonalAnalyticFamily_sourceSupported_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0)
    {a δ t l x u σ : ℝ} (ha : 0 < a)
    (hleft : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hright : Z.operator * (radialSourceMaskSymbol ε a t).operator volume = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d)) :
    let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl
      hε hεδ r hr j hσ hx hu huε).operator volume
    (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
      ((x : ℂ) + Complex.I * u)).operator =
        w * finiteDiagonalConjugation s (fun n => (v n).operator volume) Z.operator * w := by
  rw [← ordinaryDiagonalAnalyticFamily_radialMask_eq Z ε a t l r j σ
    hleft hright s v b]
  rw [ordinaryDiagonalAnalyticFamily_shifted_eq Z s v ε hδ hδt hl hε hεδ
    r hr j hσ hx hu huε (radialMaskedSymbol ε a t b)
    (radialMaskedSymbol_source ε ha b)]
  exact radialMaskedSymbol_sandwich_eq ε a t b _ _
    (sourceMask_mul_finiteDiagonal _ _ s _ hleft
      (fun n _ => boundedSymbol_operator_mul_comm volume _ (v n)))
    (finiteDiagonal_mul_sourceMask _ _ s _ hright
      (fun n _ => boundedSymbol_operator_mul_comm volume (v n) _))

theorem centralDiagonalAnalyticFamily_sourceSupported_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0)
    {a δ t x : ℝ} (ha : 0 < a)
    (hleft : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hright : Z.operator * (radialSourceMaskSymbol ε a t).operator volume = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hx
      r hr u).operator volume
    (centralDiagonalAnalyticFamily Z s v ε t r b ((x : ℂ) + Complex.I * u)).operator =
      w * finiteDiagonalConjugation s (fun n => (v n).operator volume) Z.operator * w := by
  rw [← centralDiagonalAnalyticFamily_radialMask_eq Z ε a t r hleft hright s v b]
  rw [centralDiagonalAnalyticFamily_eq Z s v ε hδ hδt hx r hr
    (radialMaskedSymbol ε a t b) u (radialMaskedSymbol_source ε ha b)]
  exact radialMaskedSymbol_sandwich_eq ε a t b _ _
    (sourceMask_mul_finiteDiagonal _ _ s _ hleft
      (fun n _ => boundedSymbol_operator_mul_comm volume _ (v n)))
    (finiteDiagonal_mul_sourceMask _ _ s _ hright
      (fun n _ => boundedSymbol_operator_mul_comm volume (v n) _))

theorem ordinaryFixedNumerator_sourceSupported_weighted_resolvent (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (K : FreeL2 d →L[ℂ] FreeL2 d) (hK : IsSelfAdjoint K)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * K = K) :
    let J := (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hu huε).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
        Ring.inverse F‖ ≤ (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hh := ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
    r hr j hσ hu huε (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) K hK (Λ := Λ)
  dsimp only at hh ⊢
  rwa [radialMaskedSymbol_sandwich_eq ε a t b _ K hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hK hsource)] at hh

theorem ordinaryShiftedFixedNumerator_sourceSupported_weighted_resolvent (ε : ℝ≥0)
    {a δ t l x u σ Λ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (K : FreeL2 d →L[ℂ] FreeL2 d) (hK : IsSelfAdjoint K)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * K = K) :
    let J := (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hx hu.le huε).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
        Ring.inverse F‖ ≤ (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hh := ordinaryShiftedFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
    r hr j hσ hx hu huε (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) K hK (Λ := Λ)
  dsimp only at hh ⊢
  rwa [radialMaskedSymbol_sandwich_eq ε a t b _ K hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hK hsource)] at hh

theorem centralFixedNumerator_sourceSupported_weighted_resolvent (ε : ℝ≥0) (hdim : 0 < d)
    {a δ t x u Λ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (K : FreeL2 d →L[ℂ] FreeL2 d) (hK : IsSelfAdjoint K)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * K = K) :
    let J := (centralUpperInverseRootSymbol ε hδ hδt hx r hr u).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
        Ring.inverse F‖ ≤ (t + 3) ^ 2 / u := by
  have hh := centralFixedNumerator_weighted_resolvent ε hdim hδ hδt hx hx2 hε hu hu2
    r hr (radialMaskedSymbol ε a t b) (radialMaskedSymbol_source ε ha b)
    (radialMaskedSymbol_real ε a t b hbreal)
    (fun ξ hξ => hang ξ (radialMaskedSymbol_ne_zero hξ)) K hK (Λ := Λ)
  dsimp only at hh ⊢
  rwa [radialMaskedSymbol_sandwich_eq ε a t b _ K hsource
    (sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t) hK hsource)] at hh

end HighDimensionalNeumannPolya
