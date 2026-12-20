module

public import HighDimensionalNeumannPolya.FiniteDiagonalConjugation
public import HighDimensionalNeumannPolya.OriginalCutoffInterpolation

/-!
The manuscript's literal finite diagonal sums of the original cutoff
numerators and both interpolation paths. Ordinary and central inverses
are taken for the whole sum, with the original common denominator.
Their bounds are independent of the number of diagonal terms.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def diagonalOriginalCutoffNumerator (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  finiteDiagonalConjugation s (fun n => (v n).operator volume)
    (originalCutoffNumerator hf hL ε ha ht)

theorem diagonalOriginalCutoffNumerator_fixed
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ) :
    IsTraceClass (diagonalOriginalCutoffNumerator hf hL ε ha ht s v) ∧
      IsSelfAdjoint (diagonalOriginalCutoffNumerator hf hL ε ha ht s v) :=
  ⟨finiteDiagonalConjugation_isTraceClass s _
    (originalCutoffNumerator_isTraceClass hf hL hfinite ε ha ht),
    finiteDiagonalConjugation_selfAdjoint s _ _
      (fun n hn => BoundedSymbol.operator_selfAdjoint _ volume (hv n hn))
      (originalCutoffNumerator_selfAdjoint hf hL ε ha ht)⟩

theorem diagonalCutoffInterpolation_fixed
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (θ : ℝ) :
    let V := fun n => (v n).operator volume
    IsTraceClass (finiteDiagonalConjugation s V
      (originalCutoffFirstSegment hf ε ha ht θ)) ∧
    IsSelfAdjoint (finiteDiagonalConjugation s V
      (originalCutoffFirstSegment hf ε ha ht θ)) ∧
    IsTraceClass (finiteDiagonalConjugation s V
      (originalCutoffSecondSegment hf hL ε ha ht θ)) ∧
    IsSelfAdjoint (finiteDiagonalConjugation s V
      (originalCutoffSecondSegment hf hL ε ha ht θ)) := by
  have h := originalCutoffInterpolation_fixed_numerators hf hL hfinite ε ha ht θ
  have hV : ∀ n ∈ s, IsSelfAdjoint ((v n).operator volume) :=
    fun n hn => BoundedSymbol.operator_selfAdjoint _ volume (hv n hn)
  exact ⟨finiteDiagonalConjugation_isTraceClass s _ h.1,
    finiteDiagonalConjugation_selfAdjoint s _ _ hV h.2.1,
    finiteDiagonalConjugation_isTraceClass s _ h.2.2.1,
    finiteDiagonalConjugation_selfAdjoint s _ _ hV h.2.2.2⟩

theorem diagonalCutoffInterpolation_segments
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (θ : ℝ) :
    let V := fun n => (v n).operator volume
    let T := finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha ht)
    let U := finiteDiagonalConjugation s V (originalCutoffDisplacementChange hf ε ha ht)
    let Y := finiteDiagonalConjugation s V (originalCutoffOrdinaryChange hf hL ε ha ht)
    finiteDiagonalConjugation s V (originalCutoffFirstSegment hf ε ha ht θ) =
      T + (θ : ℂ) • U ∧
    finiteDiagonalConjugation s V (originalCutoffSecondSegment hf hL ε ha ht θ) =
      T + U + (θ : ℂ) • Y ∧
    diagonalOriginalCutoffNumerator hf hL ε ha ht s v = T + U + Y := by
  dsimp only
  constructor
  · rw [originalCutoffFirstSegment, finiteDiagonalConjugation_add,
      finiteDiagonalConjugation_smul]
  constructor
  · rw [originalCutoffSecondSegment, finiteDiagonalConjugation_add,
      finiteDiagonalConjugation_smul, originalCutoffFirstSegment,
      finiteDiagonalConjugation_add, Complex.ofReal_one, one_smul]
  · have he := (originalCutoffInterpolation_endpoints hf hL ε ha ht).2.2
    rw [diagonalOriginalCutoffNumerator, ← he, originalCutoffSecondSegment,
      finiteDiagonalConjugation_add, Complex.ofReal_one, one_smul,
      originalCutoffFirstSegment, finiteDiagonalConjugation_add,
      Complex.ofReal_one, one_smul]

theorem diagonalSymbol_classical_multiplier (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (b m : BoundedSymbol (Point d))
    (hv : ∀ ξ, ∑ n ∈ s, (v n).symbol ξ * (v n).symbol ξ = 1) :
    b.operator volume * finiteDiagonalConjugation s
      (fun n => (v n).operator volume) (m.operator volume) * b.operator volume =
        b.operator volume * m.operator volume * b.operator volume := by
  have hs : ∑ n ∈ s, (v n).operator volume * (v n).operator volume = 1 := by
    simp_rw [← boundedSymbolMul_operator]
    rw [← boundedSymbolFinsetSum_operator, ← boundedSymbolOne_operator volume]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hv
  rw [finiteDiagonalConjugation_scalar s _ _
    (fun n _ => boundedSymbol_operator_mul_comm volume (v n) m) hs]

theorem ordinaryDiagonalCutoffInterpolation_weighted_resolvents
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
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (θ : ℝ) :
    let V := fun n => (v n).operator volume
    let J := (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hu huε).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    ∀ K ∈ ({(finiteDiagonalConjugation s V (originalCutoffFirstSegment hf ε ha
        (hδ.trans_le hδt) θ)), (finiteDiagonalConjugation s V
          (originalCutoffSecondSegment hf hL ε ha (hδ.trans_le hδt) θ))} :
            Set (FreeL2 d →L[ℂ] FreeL2 d)),
      IsTraceClass (w * K * w) ∧ IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
        ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
          Ring.inverse F‖ ≤ (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have h := diagonalCutoffInterpolation_fixed hf hL hfinite ε ha (hδ.trans_le hδt) s v hv θ
  dsimp only at h ⊢
  intro K hK
  have hk : IsTraceClass K ∧ IsSelfAdjoint K := by
    rcases hK with rfl | hK
    · exact ⟨h.1, h.2.1⟩
    · rcases hK with rfl
      exact ⟨h.2.2.1, h.2.2.2⟩
  exact ⟨(hk.1.comp_left _).comp_right _,
    ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
      r hr j hσ hu huε b hb hbreal hang K hk.2⟩

theorem centralDiagonalCutoffInterpolation_weighted_resolvents
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hdim : 0 < d)
    {a δ t z u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hz : 0 ≤ z) (hz2 : z ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (θ : ℝ) :
    let V := fun n => (v n).operator volume
    let J := (centralUpperInverseRootSymbol ε hδ hδt hz r hr u).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    ∀ K ∈ ({(finiteDiagonalConjugation s V (originalCutoffFirstSegment hf ε ha
        (hδ.trans_le hδt) θ)), (finiteDiagonalConjugation s V
          (originalCutoffSecondSegment hf hL ε ha (hδ.trans_le hδt) θ))} :
            Set (FreeL2 d →L[ℂ] FreeL2 d)),
      IsTraceClass (w * K * w) ∧ IsUnit (1 - (Λ⁻¹ : ℂ) • (w * K * w)) ∧
        ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * K * w)) *
          Ring.inverse F‖ ≤ (t + 3) ^ 2 / u := by
  have h := diagonalCutoffInterpolation_fixed hf hL hfinite ε ha (hδ.trans_le hδt) s v hv θ
  dsimp only at h ⊢
  intro K hK
  have hk : IsTraceClass K ∧ IsSelfAdjoint K := by
    rcases hK with rfl | hK
    · exact ⟨h.1, h.2.1⟩
    · rcases hK with rfl
      exact ⟨h.2.2.1, h.2.2.2⟩
  exact ⟨(hk.1.comp_left _).comp_right _,
    centralFixedNumerator_weighted_resolvent ε hdim hδ hδt hz hz2 hε hu hu2
      r hr b hb hbreal hang K hk.2⟩

end HighDimensionalNeumannPolya
