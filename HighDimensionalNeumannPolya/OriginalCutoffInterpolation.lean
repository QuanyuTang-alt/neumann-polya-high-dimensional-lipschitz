module

public import HighDimensionalNeumannPolya.OriginalCutoffPerturbation
public import HighDimensionalNeumannPolya.OriginalSignedAnalyticFamily

/-!
The two spatial-cutoff interpolation segments use the literal fixed
numerators. Every real point on both segments is self-adjoint and nuclear.
The ordinary and central continued sandwiches have genuine weighted
resolvents for every such point, with constants independent of the point.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem originalAnalyticWeight_inverse_norm_le_one (ε : ℝ≥0) (p t : ℝ) :
    ‖Ring.inverse ((originalAnalyticWeightSymbol (d := d) ε p t).operator volume)‖ ≤ 1 := by
  let F := originalAnalyticWeightSymbol (d := d) ε p t
  have hF : ∀ ξ, 1 ≤ ‖F.symbol ξ‖ := fun ξ =>
    (originalAnalyticWeightSymbol_ge_one ε p t ξ).trans (Complex.re_le_norm _)
  rw [boundedSymbolComplexInverse_operator_eq volume F (by norm_num : (0 : ℝ) < 1) hF]
  apply BoundedSymbol.norm_operator_le_of_norm_bound _ volume zero_le_one
  intro ξ
  change ‖(F.symbol ξ)⁻¹‖ ≤ 1
  rw [norm_inv]
  simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1) (hF ξ)

def originalCutoffFirstSegment (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (θ : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  originalSignedNumerator Ω ε ha ht +
    (θ : ℂ) • originalCutoffDisplacementChange hf ε ha ht

def originalCutoffSecondSegment (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (θ : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  originalCutoffFirstSegment hf ε ha ht 1 +
    (θ : ℂ) • originalCutoffOrdinaryChange hf hL ε ha ht

theorem originalCutoffInterpolation_endpoints
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    originalCutoffFirstSegment hf ε ha ht 0 = originalSignedNumerator Ω ε ha ht ∧
      originalCutoffSecondSegment hf hL ε ha ht 0 =
        originalCutoffFirstSegment hf ε ha ht 1 ∧
      originalCutoffSecondSegment hf hL ε ha ht 1 =
        originalCutoffNumerator hf hL ε ha ht := by
  constructor
  · simp [originalCutoffFirstSegment]
    ext v
    simp
  constructor
  · simp [originalCutoffSecondSegment]
    ext v
    simp
  · simp only [originalCutoffSecondSegment, originalCutoffFirstSegment,
      Complex.ofReal_one, one_smul, originalCutoffOrdinaryChange]
    abel

theorem originalCutoffInterpolation_fixed_numerators
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (θ : ℝ) :
    IsTraceClass (originalCutoffFirstSegment hf ε ha ht θ) ∧
      IsSelfAdjoint (originalCutoffFirstSegment hf ε ha ht θ) ∧
      IsTraceClass (originalCutoffSecondSegment hf hL ε ha ht θ) ∧
      IsSelfAdjoint (originalCutoffSecondSegment hf hL ε ha ht θ) := by
  have h := originalCutoffChanges_isTraceClass_and_selfAdjoint hf hL hfinite ε ha ht
  have hZ := originalSignedNumerator_isTraceClass Ω hfinite ε ha ht
  have hsZ := originalSignedNumerator_selfAdjoint Ω ε ha ht
  have hθ : IsSelfAdjoint (θ : ℂ) := by simp [isSelfAdjoint_iff]
  have hs1 : IsSelfAdjoint (originalCutoffFirstSegment hf ε ha ht 1) := by
    dsimp only [originalCutoffFirstSegment]
    rw [Complex.ofReal_one, one_smul, ContinuousLinearMap.isSelfAdjoint_iff', map_add,
      hsZ.adjoint_eq, h.2.1.adjoint_eq]
  have hsU : IsSelfAdjoint ((θ : ℂ) • originalCutoffDisplacementChange hf ε ha ht) :=
    hθ.smul h.2.1
  have hsY : IsSelfAdjoint ((θ : ℂ) • originalCutoffOrdinaryChange hf hL ε ha ht) :=
    hθ.smul h.2.2.2
  refine ⟨hZ.add (h.1.smul _), ?_,
    (hZ.add (h.1.smul _)).add (h.2.2.1.smul _), ?_⟩
  · dsimp only [originalCutoffFirstSegment]
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, hsZ.adjoint_eq, hsU.adjoint_eq]
  · dsimp only [originalCutoffSecondSegment]
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, hs1.adjoint_eq, hsY.adjoint_eq]

theorem originalCutoffInterpolation_sandwich
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : FreeL2 d →L[ℂ] FreeL2 d) (θ : ℝ) :
    w * originalCutoffFirstSegment hf ε ha ht θ * w =
      w * originalSignedNumerator Ω ε ha ht * w +
        (θ : ℂ) • (w * originalCutoffDisplacementChange hf ε ha ht * w) ∧
      w * originalCutoffSecondSegment hf hL ε ha ht θ * w =
        w * originalSignedNumerator Ω ε ha ht * w +
          w * originalCutoffDisplacementChange hf ε ha ht * w +
            (θ : ℂ) • (w * originalCutoffOrdinaryChange hf hL ε ha ht * w) := by
  simp only [originalCutoffFirstSegment, originalCutoffSecondSegment,
    Complex.ofReal_one, one_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨True.intro, True.intro⟩

theorem ordinaryFixedNumerator_weighted_resolvent (ε : ℝ≥0)
    {δ t l u σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (K : FreeL2 d →L[ℂ] FreeL2 d) (hK : IsSelfAdjoint K) :
    let J := (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hu huε).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
        Ring.inverse F‖ ≤ (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hΛ : IsSelfAdjoint (Λ⁻¹ : ℂ) := by simp [isSelfAdjoint_iff]
  have h := ordinary_originalAngularResolvent_bound ε hδ hδt hl hl2 hε hεδ r hr
    j hσ hu huε b hb hbreal hang ((Λ⁻¹ : ℂ) • K) (hΛ.smul hK)
  dsimp only at h ⊢
  rw [boundedSymbol_operator_mul_comm volume
    (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε) b] at h
  simpa only [mul_smul_comm, smul_mul_assoc, mul_assoc] using h

theorem centralFixedNumerator_weighted_resolvent (ε : ℝ≥0) (hdim : 0 < d)
    {δ t s u Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (K : FreeL2 d →L[ℂ] FreeL2 d) (hK : IsSelfAdjoint K) :
    let J := (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
        Ring.inverse F‖ ≤ (t + 3) ^ 2 / u := by
  have hΛ : IsSelfAdjoint (Λ⁻¹ : ℂ) := by simp [isSelfAdjoint_iff]
  have h := central_originalAngularResolvent_bound ε hdim hδ hδt hs hs2 hε hu hu2
    r hr b hb hbreal hang ((Λ⁻¹ : ℂ) • K) (hΛ.smul hK)
  dsimp only at h ⊢
  rw [boundedSymbol_operator_mul_comm volume
    (centralUpperInverseRootSymbol ε hδ hδt hs r hr u) b] at h
  simpa only [mul_smul_comm, smul_mul_assoc, mul_assoc] using h

theorem ordinaryCutoffInterpolation_weighted_resolvents
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) (θ : ℝ) :
    let J := (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hu huε).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    ∀ K ∈ ({originalCutoffFirstSegment hf ε ha (hδ.trans_le hδt) θ,
      originalCutoffSecondSegment hf hL ε ha (hδ.trans_le hδt) θ} :
        Set (FreeL2 d →L[ℂ] FreeL2 d)),
      IsTraceClass (w * K * w) ∧ IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
        ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
          Ring.inverse F‖ ≤ (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have h := originalCutoffInterpolation_fixed_numerators hf hL hfinite ε ha
    (hδ.trans_le hδt) θ
  dsimp only
  intro K hK
  have hk : IsTraceClass K ∧ IsSelfAdjoint K := by
    rcases hK with rfl | hK
    · exact ⟨h.1, h.2.1⟩
    · rcases hK with rfl
      exact ⟨h.2.2.1, h.2.2.2⟩
  exact ⟨(hk.1.comp_left _).comp_right _,
    ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
      r hr j hσ hu huε b hb hbreal hang K hk.2⟩

theorem centralCutoffInterpolation_weighted_resolvents
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hdim : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) (θ : ℝ) :
    let J := (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    ∀ K ∈ ({originalCutoffFirstSegment hf ε ha (hδ.trans_le hδt) θ,
      originalCutoffSecondSegment hf hL ε ha (hδ.trans_le hδt) θ} :
        Set (FreeL2 d →L[ℂ] FreeL2 d)),
      IsTraceClass (w * K * w) ∧ IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
        ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
          Ring.inverse F‖ ≤ (t + 3) ^ 2 / u := by
  have h := originalCutoffInterpolation_fixed_numerators hf hL hfinite ε ha
    (hδ.trans_le hδt) θ
  dsimp only
  intro K hK
  have hk : IsTraceClass K ∧ IsSelfAdjoint K := by
    rcases hK with rfl | hK
    · exact ⟨h.1, h.2.1⟩
    · rcases hK with rfl
      exact ⟨h.2.2.1, h.2.2.2⟩
  exact ⟨(hk.1.comp_left _).comp_right _,
    centralFixedNumerator_weighted_resolvent ε hdim hδ hδt hs hs2 hε hu hu2
      r hr b hb hbreal hang K hk.2⟩

end HighDimensionalNeumannPolya
