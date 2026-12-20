module

public import HighDimensionalNeumannPolya.OrdinaryRealAnalyticFamily

/-!
Both original families are analytic in nuclear norm across their
admissible real parameters. The fixed nuclear numerator is composed
with the actual analytic localized multipliers.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

namespace TraceOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem analyticAt_compLeft {A : ℂ → TraceOperator H H} {B : ℂ → H →L[ℂ] H}
    {z : ℂ} (hB : AnalyticAt ℂ B z) (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun w => compLeft (B w) (A w)) z :=
  (compLeft_boundedBilinear (H := H) (K := H) (L := H)).toContinuousLinearMap.analyticAt_bilinear _
    |>.comp (f := fun w => (B w, A w)) (hB.prod hA)

theorem analyticAt_compRight {A : ℂ → TraceOperator H H} {B : ℂ → H →L[ℂ] H}
    {z : ℂ} (hB : AnalyticAt ℂ B z) (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun w => compRight (B w) (A w)) z :=
  (compRight_boundedBilinear (H := H) (K := H) (L := H)).toContinuousLinearMap.analyticAt_bilinear _
    |>.comp (f := fun w => (B w, A w)) (hB.prod hA)

theorem analyticAt_localizedSandwich (Q : TraceOperator H H)
    {l r : ℂ → H →L[ℂ] H} {z : ℂ}
    (hl : AnalyticAt ℂ l z) (hr : AnalyticAt ℂ r z) :
    AnalyticAt ℂ (fun w => localizedSandwich Q (l w) (r w)) z :=
  analyticAt_compRight hr (analyticAt_compLeft hl (analyticAt_const (v := Q)))

end TraceOperator

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_real_nuclear_analyticAt
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l s σ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b) (s : ℂ) := by
  have h := ordinaryLocalizedAnalyticFamily_real_analyticAt ε hδ hδt hl hε hεδ
    r hr j hσ hs b
  exact TraceOperator.analyticAt_localizedSandwich _ h h

theorem centralSignedAnalyticFamily_real_nuclear_analyticAt
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b) (s : ℂ) := by
  have h := centralLocalizedAnalyticFamily_analyticAt ε t r b hδ
    (by
      intro ξ
      have hh := compactOriginalCentral_re_lower (originalAnalyticFrequencySet ε t)
        ε hδ hδt hs r hr 0 ξ
      simpa only [Complex.ofReal_zero, mul_zero, add_zero,
        compactOriginalCentral_apply] using hh)
  exact TraceOperator.analyticAt_localizedSandwich _ h h

end HighDimensionalNeumannPolya
