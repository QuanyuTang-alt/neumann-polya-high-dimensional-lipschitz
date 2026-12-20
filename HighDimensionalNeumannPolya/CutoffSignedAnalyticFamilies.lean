module

public import HighDimensionalNeumannPolya.ShiftedOrdinaryCutoffLogBound
public import HighDimensionalNeumannPolya.CentralCutoffLogBound

/-!
The two literal cutoff numerators as nuclear holomorphic families.
Their logarithmic differences agree exactly with the already bounded
two-segment cutoff logarithm on the actual upper strips.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def ordinaryCutoffSignedAnalyticFamily
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d)) (z : ℂ) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  TraceOperator.localizedSandwich (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
    (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)
    (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)

def centralCutoffSignedAnalyticFamily
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (r : Point d) (b : BoundedSymbol (Point d)) (z : ℂ) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  TraceOperator.localizedSandwich (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
    (centralLocalizedAnalyticFamily ε t r b z)
    (centralLocalizedAnalyticFamily ε t r b z)

def ordinaryCutoffLogAnalyticDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d)) (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha ht l r j σ b z) Λ).operator -
      operatorTrace (TraceOperator.spectralLog
        (ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ b z) Λ).operator

def centralCutoffLogAnalyticDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (r : Point d) (b : BoundedSymbol (Point d)) (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (centralCutoffSignedAnalyticFamily hf hL hfinite ε ha ht r b z) Λ).operator -
      operatorTrace (TraceOperator.spectralLog
        (centralSignedAnalyticFamily Ω hfinite ε ha ht r b z) Λ).operator

theorem ordinaryCutoffSignedAnalyticFamily_shifted_analyticAt
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) l r j σ b) ((s : ℂ) + Complex.I * u) := by
  have hh := ordinaryLocalizedAnalyticFamily_shifted_analyticAt ε hδ hδt hl hε hεδ
    r hr j hσ hs hu huε b
  exact TraceOperator.analyticAt_localizedSandwich _ hh hh

theorem centralCutoffSignedAnalyticFamily_analyticAt
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) :
    AnalyticAt ℂ (centralCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) r b) ((s : ℂ) + Complex.I * u) := by
  have hh := centralLocalizedAnalyticFamily_analyticAt ε t r b hδ (by
    intro ξ
    have hh := compactOriginalCentral_re_lower (originalAnalyticFrequencySet ε t)
      ε hδ hδt hs r hr u ξ
    simpa only [compactOriginalCentral_apply] using hh)
  exact TraceOperator.analyticAt_localizedSandwich _ hh hh

theorem ordinaryCutoffSignedAnalyticFamily_shifted_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu huε).operator volume
    (ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
      l r j σ b ((s : ℂ) + Complex.I * u)).operator =
        w * originalCutoffNumerator hf hL ε ha (hδ.trans_le hδt) * w := by
  simp only [ordinaryCutoffSignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalCutoffTraceNumerator, ordinaryLocalizedAnalyticFamily_shifted_eq ε hδ hδt hl hε hεδ
      r hr j hσ hs hu huε b hb, mul_assoc]

theorem centralCutoffSignedAnalyticFamily_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ)
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
    (centralCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
      r b ((s : ℂ) + Complex.I * u)).operator =
        w * originalCutoffNumerator hf hL ε ha (hδ.trans_le hδt) * w := by
  simp only [centralCutoffSignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
    originalCutoffTraceNumerator, centralLocalizedAnalyticFamily_eq ε hδ hδt hs r hr b u hb,
    mul_assoc]

theorem ordinaryCutoffLogAnalyticDifference_shifted_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) (Λ : ℝ) :
    let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu huε).operator volume
    ordinaryCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      l r j σ b Λ ((s : ℂ) + Complex.I * u) =
        originalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) w Λ := by
  let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
    r hr j hσ hs hu huε).operator volume
  have hTf := (originalCutoffTraceOperator_segments hf hL hfinite ε ha
    (hδ.trans_le hδt) w 0).2.2
  have hTf' := ordinaryCutoffSignedAnalyticFamily_shifted_eq hf hL hfinite ε ha hδ hδt
    hl hε hεδ r hr j hσ hs hu huε b hb
  have hT := ordinaryLocalizedAnalyticFamily_shifted_eq ε hδ hδt hl hε hεδ
    r hr j hσ hs hu huε b hb
  have he : ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
      l r j σ b ((s : ℂ) + Complex.I * u) =
        originalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) w +
          originalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w +
            originalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w :=
    TraceOperator.ext (hTf'.trans hTf.symm)
  have he₀ : ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      l r j σ b ((s : ℂ) + Complex.I * u) =
        originalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) w := by
    apply TraceOperator.ext
    simp only [ordinarySignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
      originalSignedTraceNumerator_operator, hT, originalCutoffBaseTraceOperator, w, mul_assoc]
  unfold originalCutoffTraceLogDifference ordinaryCutoffLogAnalyticDifference
  rw [he, he₀]

theorem centralCutoffLogAnalyticDifference_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ)
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) (Λ : ℝ) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
    centralCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      r b Λ ((s : ℂ) + Complex.I * u) =
        originalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) w Λ := by
  let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).operator volume
  have hTf := (originalCutoffTraceOperator_segments hf hL hfinite ε ha
    (hδ.trans_le hδt) w 0).2.2
  have hTf' := centralCutoffSignedAnalyticFamily_eq hf hL hfinite ε ha hδ hδt hs r hr b u hb
  have hT := centralLocalizedAnalyticFamily_eq ε hδ hδt hs r hr b u hb
  have he : centralCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
      r b ((s : ℂ) + Complex.I * u) =
        originalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) w +
          originalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w +
            originalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) w :=
    TraceOperator.ext (hTf'.trans hTf.symm)
  have he₀ : centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
      r b ((s : ℂ) + Complex.I * u) =
        originalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) w := by
    apply TraceOperator.ext
    simp only [centralSignedAnalyticFamily, TraceOperator.localizedSandwich_operator,
      originalSignedTraceNumerator_operator, hT, originalCutoffBaseTraceOperator, w, mul_assoc]
  unfold originalCutoffTraceLogDifference centralCutoffLogAnalyticDifference
  rw [he, he₀]

end HighDimensionalNeumannPolya
