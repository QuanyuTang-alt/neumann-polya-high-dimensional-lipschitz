module

public import HighDimensionalNeumannPolya.ConvexSplitTrace
public import HighDimensionalNeumannPolya.CyclicProjectionWords

/-!
The actual cutoff derivative may occur at any place in a cyclic word.
Compact frequency support supplies its trace-class corner. The
rotation and split-word estimate then retain the high gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem convexLowXIncrement_cyclic_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) (us vs : List FixedProductPowers) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr w
    let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
    let F := cfc (fun z : ℂ => deriv f z.re) b
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR0 hs hs1 r hr
    IsTraceClass (P * F * projectionWord P (us.map letter) * D *
      projectionWord P (vs.map letter)) ∧
      IsTraceClass (P * (D * projectionFreeProduct (vs.map letter) * F *
        projectionFreeProduct (us.map letter)) * P) ∧
      ‖operatorTrace (P * F * projectionWord P (us.map letter) * D *
          projectionWord P (vs.map letter)) -
        operatorTrace (P * (D * projectionFreeProduct (vs.map letter) * F *
          projectionFreeProduct (us.map letter)) * P)‖ ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexSplitTraceConstant ε a ha δ T R .highX (convexIncrementPowers w) vs us q f *
            relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  let P := positionProjection Ω
  let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr w
  let m := convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
    R s .highX (2 * (R - 1)) (convexIncrementPowers w)
  have hm : D = m.operator volume :=
    convexLowXIncrementOperator_marked ε ha hδ hδt hl hR0 hs hs1 r hr w
  have hmSupport (ξ : Point d)
      (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) : m.symbol ξ = 0 :=
    supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalConvexMarkedRetainedProduct ε ha (hδ.trans_le hδt) hl r hr
        R s .highX (2 * (R - 1)) (convexIncrementPowers w))
      (physicalConvexMarkedRetainedProduct_supported ε ha t l r
        R s .highX (2 * (R - 1)) (convexIncrementPowers w)) ξ hξ
  have hD : IsTraceClass (P * D * P) := by
    rw [hm]
    exact (supported_symbol_corner_trace Ω hfinite m
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t) hmSupport).1
  let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
  let F := cfc (fun z : ℂ => deriv f z.re) b
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR0 hs hs1 r hr
  have hcyc := projectionWord_insert_trace_cyclic P D F (positionProjection_idempotent Ω)
    hD (us.map letter) (vs.map letter)
  have h := convexRetainedMarked_split_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR0 hs hs1 hp r hr .highX (H := 2 * (R - 1))
    (by linarith) (convexIncrementPowers w) vs us
  dsimp only at h ⊢
  rw [← hm] at h
  exact ⟨hcyc.1, h.2.1, by rw [hcyc.2.2]; exact h.2.2⟩

end HighDimensionalNeumannPolya
