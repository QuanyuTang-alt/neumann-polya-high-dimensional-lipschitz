module

public import HighDimensionalNeumannPolya.DiagonalAnalyticLogHolomorphy

/-!
The analytic cutoff-minus-base logarithm is the already bounded
principal logarithm of the actual whole diagonal sum.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def ordinaryDiagonalCutoffLogAnalyticDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : BoundedSymbol (Point d)) (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (ordinaryDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
      s v ε t l r j σ b z) Λ).operator -
    operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
        s v ε t l r j σ b z) Λ).operator

def centralDiagonalCutoffLogAnalyticDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (b : BoundedSymbol (Point d)) (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (centralDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
      s v ε t r b z) Λ).operator -
    operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
        s v ε t r b z) Λ).operator

theorem ordinaryDiagonalCutoffLogAnalyticDifference_shifted_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l x u σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) (Λ : ℝ) :
    let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hx hu huε).operator volume
    ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v l r j σ b Λ ((x : ℂ) + Complex.I * u) =
        diagonalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) s v w Λ := by
  let w := b.operator volume * (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
    r hr j hσ hx hu huε).operator volume
  have hTf := (diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
    (hδ.trans_le hδt) s v w 0).2.2
  have he₁ : ordinaryDiagonalAnalyticFamily
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        s v ε t l r j σ b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w +
        diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w +
          diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [ordinaryDiagonalAnalyticFamily_shifted_eq _ s v ε hδ hδt hl hε hεδ
      r hr j hσ hx hu huε b hb]
    exact hTf.symm
  have he₀ : ordinaryDiagonalAnalyticFamily
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        s v ε t l r j σ b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [ordinaryDiagonalAnalyticFamily_shifted_eq _ s v ε hδ hδt hl hε hεδ
      r hr j hσ hx hu huε b hb]
    rfl
  unfold ordinaryDiagonalCutoffLogAnalyticDifference diagonalCutoffTraceLogDifference
  rw [he₁, he₀]

theorem centralDiagonalCutoffLogAnalyticDifference_eq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hx : 0 ≤ x)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ)
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) (Λ : ℝ) :
    let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hx r hr u).operator volume
    centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v r b Λ ((x : ℂ) + Complex.I * u) =
        diagonalCutoffTraceLogDifference hf hL hfinite ε ha (hδ.trans_le hδt) s v w Λ := by
  let w := b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt hx r hr u).operator volume
  have hTf := (diagonalCutoffTraceOperator_segments hf hL hfinite ε ha
    (hδ.trans_le hδt) s v w 0).2.2
  have he₁ : centralDiagonalAnalyticFamily
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        s v ε t r b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w +
        diagonalCutoffDisplacementTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w +
          diagonalCutoffOrdinaryTraceOperator hf hL hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [centralDiagonalAnalyticFamily_eq _ s v ε hδ hδt hx r hr b u hb]
    exact hTf.symm
  have he₀ : centralDiagonalAnalyticFamily
      (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        s v ε t r b ((x : ℂ) + Complex.I * u) =
      diagonalCutoffBaseTraceOperator Ω hfinite ε ha (hδ.trans_le hδt) s v w := by
    apply TraceOperator.ext
    rw [centralDiagonalAnalyticFamily_eq _ s v ε hδ hδt hx r hr b u hb]
    rfl
  unfold centralDiagonalCutoffLogAnalyticDifference diagonalCutoffTraceLogDifference
  rw [he₁, he₀]

end HighDimensionalNeumannPolya
