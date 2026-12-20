module

public import HighDimensionalNeumannPolya.DiagonalCutoffTraceLog
public import HighDimensionalNeumannPolya.CutoffSignedAnalyticFamilies

/-!
Nuclear analytic families for the whole finite diagonal sum of any
fixed nuclear numerator. The fixed numerator may be the original
signed, cutoff, or interpolated numerator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

def diagonalTraceNumerator (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨finiteDiagonalConjugation s (fun n => (v n).operator volume) Z.operator,
    finiteDiagonalConjugation_isTraceClass s _ Z.traceClass⟩

@[simp] theorem diagonalTraceNumerator_operator
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) :
    (diagonalTraceNumerator Z s v).operator =
      finiteDiagonalConjugation s (fun n => (v n).operator volume) Z.operator := rfl

theorem diagonalTraceNumerator_selfAdjoint
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ) :
    IsSelfAdjoint (diagonalTraceNumerator Z s v).operator :=
  finiteDiagonalConjugation_selfAdjoint s _ _
    (fun n hn => BoundedSymbol.operator_selfAdjoint _ volume (hv n hn)) hZ

def ordinaryDiagonalAnalyticFamily
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (ε : ℝ≥0) (t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : BoundedSymbol (Point d)) (z : ℂ) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  TraceOperator.localizedSandwich (diagonalTraceNumerator Z s v)
    (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)
    (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)

def centralDiagonalAnalyticFamily
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (b : BoundedSymbol (Point d)) (z : ℂ) : TraceOperator (FreeL2 d) (FreeL2 d) :=
  TraceOperator.localizedSandwich (diagonalTraceNumerator Z s v)
    (centralLocalizedAnalyticFamily ε t r b z)
    (centralLocalizedAnalyticFamily ε t r b z)

theorem ordinaryDiagonalAnalyticFamily_shifted_analyticAt
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0)
    {δ t l x u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b)
      ((x : ℂ) + Complex.I * u) := by
  have hh := ordinaryLocalizedAnalyticFamily_shifted_analyticAt ε hδ hδt hl hε hεδ
    r hr j hσ hx hu huε b
  exact TraceOperator.analyticAt_localizedSandwich _ hh hh

theorem centralDiagonalAnalyticFamily_analyticAt
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0)
    {δ t x : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) :
    AnalyticAt ℂ (centralDiagonalAnalyticFamily Z s v ε t r b)
      ((x : ℂ) + Complex.I * u) := by
  have hh := centralLocalizedAnalyticFamily_analyticAt ε t r b hδ (by
    intro ξ
    have hh := compactOriginalCentral_re_lower (originalAnalyticFrequencySet ε t)
      ε hδ hδt hx r hr u ξ
    simpa only [compactOriginalCentral_apply] using hh)
  exact TraceOperator.analyticAt_localizedSandwich _ hh hh

theorem ordinaryDiagonalAnalyticFamily_shifted_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0)
    {δ t l x u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hx hu huε).operator volume
    (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
      ((x : ℂ) + Complex.I * u)).operator =
        w * finiteDiagonalConjugation s (fun n => (v n).operator volume) Z.operator * w := by
  simp only [ordinaryDiagonalAnalyticFamily, TraceOperator.localizedSandwich_operator,
    diagonalTraceNumerator_operator, ordinaryLocalizedAnalyticFamily_shifted_eq ε hδ hδt hl
      hε hεδ r hr j hσ hx hu huε b hb]

theorem centralDiagonalAnalyticFamily_eq
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (s : Finset ι) (v : ι → BoundedSymbol (Point d)) (ε : ℝ≥0)
    {δ t x : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ)
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hx r hr u).operator volume
    (centralDiagonalAnalyticFamily Z s v ε t r b ((x : ℂ) + Complex.I * u)).operator =
      w * finiteDiagonalConjugation s (fun n => (v n).operator volume) Z.operator * w := by
  simp only [centralDiagonalAnalyticFamily, TraceOperator.localizedSandwich_operator,
    diagonalTraceNumerator_operator, centralLocalizedAnalyticFamily_eq ε hδ hδt hx r hr b u hb]

theorem ordinaryDiagonalAnalyticFamily_shifted_resolvent
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l x u σ Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    let A := (Λ⁻¹ : ℂ) • (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
      ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hfixed := diagonalTraceNumerator_selfAdjoint Z hZ s v hv
  have hscaled : IsSelfAdjoint ((Λ⁻¹ : ℂ) • (diagonalTraceNumerator Z s v).operator) :=
    (by simp [isSelfAdjoint_iff] : IsSelfAdjoint (Λ⁻¹ : ℂ)).smul hfixed
  have hh := ordinary_shifted_originalAngularResolvent_bound ε hδ hδt hl hl2 hε hεδ
    r hr j hσ hx hu huε b hb hbreal hang _ hscaled
  dsimp only at hh ⊢
  rw [ordinaryDiagonalAnalyticFamily_shifted_eq Z s v ε hδ hδt hl hε hεδ
    r hr j hσ hx hu.le huε b hb]
  simpa only [diagonalTraceNumerator_operator, mul_smul_comm, smul_mul_assoc,
    boundedSymbol_operator_mul_comm volume
      (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
        r hr j hσ hx hu.le huε) b, mul_assoc] using hh

theorem centralDiagonalAnalyticFamily_resolvent
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t x u Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x) (hx2 : x ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    let A := (Λ⁻¹ : ℂ) • (centralDiagonalAnalyticFamily Z s v ε t r b
      ((x : ℂ) + Complex.I * u)).operator
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - A) ∧ ‖Ring.inverse F * relativeResolvent A * Ring.inverse F‖ ≤
      (t + 3) ^ 2 / u := by
  have hh := centralFixedNumerator_weighted_resolvent ε hd hδ hδt hx hx2 hε hu hu2
    r hr b hb hbreal hang _ (diagonalTraceNumerator_selfAdjoint Z hZ s v hv) (Λ := Λ)
  dsimp only at hh ⊢
  rw [centralDiagonalAnalyticFamily_eq Z s v ε hδ hδt hx r hr b u hb]
  exact hh

end HighDimensionalNeumannPolya
