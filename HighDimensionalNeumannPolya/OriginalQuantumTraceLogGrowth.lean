module

public import HighDimensionalNeumannPolya.LocalNuclearTraceLogGrowth
public import HighDimensionalNeumannPolya.OriginalQuantumDeterminantGrowth

/-!
Both original quantum families have a locally uniformly bounded imaginary
logarithmic trace and at most logarithmic full trace growth on their
admissible upper parameter strips. Threshold equalities are included.
All positive resolvent and finite determinant premises are discharged.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HasLocalUpperTraceLogBounds (A : ℂ → TraceOperator H H) (S : Set ℂ) (s Λ : ℝ) : Prop :=
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ w in 𝓝 (s : ℂ), w ∈ S → 0 < w.im →
    ‖operatorTrace (TraceOperator.spectralLog (A w) Λ).operator‖ ≤
        C * (1 + |Real.log w.im|) ∧
      |(operatorTrace (TraceOperator.spectralLog (A w) Λ).operator).im| ≤ M

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ordinaryUpperParameterStrip (ε : ℝ≥0) (j : Fin d) : Set ℂ :=
  {w | |w.re| ≤ ε * decayWeight j.val ∧ w.im ≤ ε * decayWeight j.val}

def centralUpperParameterStrip : Set ℂ :=
  {w | 0 ≤ w.re ∧ w.re ≤ 2 ∧ w.im ≤ 1 / 2}

theorem ordinarySignedAnalyticFamily_local_traceLog_growth
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) :
    HasLocalUpperTraceLogBounds (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b) (ordinaryUpperParameterStrip ε j) s Λ := by
  obtain ⟨ρ, hρ, hρΛ, hreg, _hselect, hgrowth⟩ :=
    ordinarySignedAnalyticFamily_inclusive_determinant_growth Ω hfinite ε ha hδ hδt
      hl hl₂ hεpos hε hεδ r hr j hσ hs b hb hbreal hangular hΛ
  obtain ⟨C, M, hC, hM, hbound⟩ := localFiniteDeterminantGrowth_trace_bounds
    (ordinarySignedAnalyticFamily_real_nuclear_analyticAt Ω hfinite ε ha hδ hδt hl
      hε hεδ r hr j hσ hs b)
    (ordinarySignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ s b hbreal)
    hρ hρΛ.le hreg hgrowth
  refine ⟨C, M, hC, hM, ?_⟩
  filter_upwards [hbound] with w hw
  intro hstrip him
  apply hw him
  intro R hR
  have he : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
    apply Complex.ext <;> simp
  simpa only [he] using
    (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt hl hl₂
      hR hε hεδ r hr j hσ hstrip.1 him hstrip.2 b hb hbreal hangular).1

theorem centralSignedAnalyticFamily_local_traceLog_growth
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t s Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s) (hs₂ : s ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) :
    HasLocalUpperTraceLogBounds (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b) centralUpperParameterStrip s Λ := by
  obtain ⟨ρ, hρ, hρΛ, hreg, _hselect, hgrowth⟩ :=
    centralSignedAnalyticFamily_inclusive_determinant_growth Ω hfinite ε hd ha hδ hδt
      hs hs₂ hε r hr b hb hbreal hangular hΛ
  obtain ⟨C, M, hC, hM, hbound⟩ := localFiniteDeterminantGrowth_trace_bounds
    (centralSignedAnalyticFamily_real_nuclear_analyticAt Ω hfinite ε ha hδ hδt hs r hr b)
    (centralSignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) r s b hbreal)
    hρ hρΛ.le hreg hgrowth
  refine ⟨C, M, hC, hM, ?_⟩
  filter_upwards [hbound] with w hw
  intro hstrip him
  apply hw him
  intro R hR
  have he : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
    apply Complex.ext <;> simp
  simpa only [he] using
    (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt hstrip.1
      hstrip.2.1 hR hε him hstrip.2.2 r hr b hb hbreal hangular).1

end HighDimensionalNeumannPolya
