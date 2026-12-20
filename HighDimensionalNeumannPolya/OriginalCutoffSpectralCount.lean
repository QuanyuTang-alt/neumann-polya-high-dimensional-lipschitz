module

public import HighDimensionalNeumannPolya.OriginalCutoffRealCount
public import HighDimensionalNeumannPolya.CutoffQuantumSpectralDirection
public import HighDimensionalNeumannPolya.WholeNumeratorIndex

/-!
The actual strict spectral dimensions of both cutoff families at every
threshold at least one are bounded by the actual Neumann count.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem operatorPositiveIndex_scalarShift_le_one (A : H →L[ℂ] H)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    operatorPositiveIndex (A - (Λ : ℂ) • 1) ≤ operatorPositiveIndex (A - 1) := by
  apply operatorPositiveIndex_le_of_pullback _ _ (LinearMap.id : H →ₗ[ℂ] H)
  intro u
  have h₁ : (⟪u, (A - 1) u⟫_ℂ).re = (⟪u, A u⟫_ℂ).re - ‖u‖ ^ 2 := by
    change (⟪u, (A - ContinuousLinearMap.id ℂ H) u⟫_ℂ).re = _
    simpa only [Complex.ofReal_one, one_smul, one_mul] using scalarShift_inner A 1 u
  change (⟪u, (A - (Λ : ℂ) • ContinuousLinearMap.id ℂ H) u⟫_ℂ).re ≤
    (⟪u, (A - 1) u⟫_ℂ).re
  rw [scalarShift_inner, h₁]
  exact sub_le_sub_left (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hΛ (sq_nonneg ‖u‖)) _

theorem strictSpectralDimension_scalarShift_le_one (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    extendedDimension (positiveSpectralSubspace (A - (Λ : ℂ) • 1)) ≤
      operatorPositiveIndex (A - 1) := by
  have hscale : IsSelfAdjoint ((Λ : ℂ) • (1 : H →L[ℂ] H)) :=
    (show IsSelfAdjoint (Λ : ℂ) by
      simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]).smul
        (IsSelfAdjoint.one _)
  exact (operatorPositiveIndex_eq_spectral_dimension _ (hA.sub hscale)).symm.le.trans
    (operatorPositiveIndex_scalarShift_le_one A hΛ)

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem ordinaryCutoffSignedAnalyticFamily_real_spectralDimension_le_count
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hd : 0 < d) (ε : ℝ≥0)
    {a δ t l s σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) (hΛ : 1 ≤ Λ) :
    extendedDimension (positiveSpectralSubspace
      ((ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
        l r j σ b (s : ℂ)).operator - (Λ : ℂ) • 1)) ≤ count Ω ((d : ℝ) / 2) := by
  exact (strictSpectralDimension_scalarShift_le_one _
    (ordinaryCutoffSignedAnalyticFamily_real_selfAdjoint hf hL hfinite ε ha
      (hδ.trans_le hδt) l r j σ s b hbreal) hΛ).trans
    (ordinaryCutoffSignedAnalyticFamily_real_index_le_count hf hL hfinite hd ε ha hδ hδt hl
      hε hεδ r hr j hσ hs b hb hbreal hbn)

theorem centralCutoffSignedAnalyticFamily_real_spectralDimension_le_count
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hd : 0 < d) (ε : ℝ≥0)
    {a δ t s Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) (hΛ : 1 ≤ Λ) :
    extendedDimension (positiveSpectralSubspace
      ((centralCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
        r b (s : ℂ)).operator - (Λ : ℂ) • 1)) ≤ count Ω ((d : ℝ) / 2) := by
  exact (strictSpectralDimension_scalarShift_le_one _
    (centralCutoffSignedAnalyticFamily_real_selfAdjoint hf hL hfinite ε ha
      (hδ.trans_le hδt) r s b hbreal) hΛ).trans
    (centralCutoffSignedAnalyticFamily_real_index_le_count hf hL hfinite hd ε ha hδ hδt hs
      r hr b hb hbreal hbn)

end HighDimensionalNeumannPolya
