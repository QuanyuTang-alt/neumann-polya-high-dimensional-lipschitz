module

public import HighDimensionalNeumannPolya.ConvexDerivativeWords
public import HighDimensionalNeumannPolya.ConvexSingleTrace

/-!
The marked cyclic linear Taylor term of the actual convex numerator.
The single-position trace and three distinguished projection words
retain the exponential high gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexRetainedMarkedLinearTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers)
    (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  let C v := convexRetainedMarkedDerivativeConstant ε a ha δ T R k v q f
  fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) ConvexRetainedPowers.advance C z
      [fixedLowXXRootPowers, fixedLowXRootPowers] +
    fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) ConvexRetainedPowers.advance C z
      [fixedLowXRootPowers, fixedLowXXRootPowers] +
    fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) ConvexRetainedPowers.advance C z
      [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers] +
    (q : ℝ) * convexRetainedMarkedDampedSingleTraceConstant ε a ha δ T k z
      fixedLowXRootPowers fixedLowXRootPowers +
    C z * Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T
      fixedLowXRootPowers fixedLowXRootPowers)

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem convexDampedNumerator_marked_linear_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
    IsTraceClass (markedCyclicLinearTerm P A b M f) ∧
      ‖operatorTrace (markedCyclicLinearTerm P A b M f)‖ ≤ fixedProductMarkGain ε k H *
        convexRetainedMarkedLinearTraceConstant ε a ha δ T R k z q f *
          relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
  let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
  let m := convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z
  let M := m.operator volume
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let C v := convexRetainedMarkedDerivativeConstant ε a ha δ T R k v q f
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  let L := convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr
    fixedLowXRootPowers fixedLowXRootPowers τ hτ s
  let D (us : List FixedProductPowers) :=
    P * (M * F) * projectionWord P (us.map letter) -
      P * (M * F * projectionFreeProduct (us.map letter)) * P
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  have hD (us : List FixedProductPowers) : IsTraceClass (D us) ∧
      ‖operatorTrace (D us)‖ ≤ fixedProductMarkGain ε k H *
        fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) ConvexRetainedPowers.advance C z us *
          relativeHeatMass Ω hfinite := by
    have h := convexRetainedMarkedDerivativeWord_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
      ha hδ hδt htT hl hl2 hR hs hs1 hp0 r hr k hH z us
    exact ⟨h.1.sub h.2.1, by
      dsimp only [D]
      rw [operatorTrace_sub_traceClass h.1 h.2.1]
      exact h.2.2⟩
  have h₁ := hD [fixedLowXXRootPowers, fixedLowXRootPowers]
  have h₂ := hD [fixedLowXRootPowers, fixedLowXXRootPowers]
  have h₃ := hD [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers]
  have hcomm := convexReference_marked_derivative_commutator_control hf hcomp hf' q hq
    Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hs hs1 hp0 r hr k hH z
  have hL := convexLowXDamped_hilbertSchmidt_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ
  let bs := convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hfm : F * M = M * F := by
    rw [hn]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hsingle : IsTraceClass (P * (M * F) * L) ∧
      ‖operatorTrace (P * (M * F) * L)‖ ≤ fixedProductMarkGain ε k H *
        ((q : ℝ) * convexRetainedMarkedDampedSingleTraceConstant ε a ha δ T k z
          fixedLowXRootPowers fixedLowXRootPowers) * relativeHeatMass Ω hfinite := by
    have h := convexRetainedMarkedDamped_weighted_single_trace Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hs hs1 hp r hr k hH z fixedLowXRootPowers fixedLowXRootPowers τ hτ n
    have he : P * n.operator volume * M * L = P * (M * F) * L := by
      rw [← hn, mul_assoc P F M, hfm]
    exact ⟨he ▸ h.1, he ▸ h.2⟩
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hcorner := projectionSandwich_singlePosition_trace_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB
    (mul_nonneg (fixedProductMarkGain_pos ε k H).le
      (convexRetainedMarkedDerivativeConstant_nonneg ε a ha hδ hR k z q f))
    hcomm.1 hcomm.2 hL.1 hL.2 hsingle.1 hsingle.2
  have h₄ : IsTraceClass (P * M * F * P * L * P) ∧
      ‖operatorTrace (P * M * F * P * L * P)‖ ≤ fixedProductMarkGain ε k H *
        ((q : ℝ) * convexRetainedMarkedDampedSingleTraceConstant ε a ha δ T k z
          fixedLowXRootPowers fixedLowXRootPowers +
          C z * Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T
            fixedLowXRootPowers fixedLowXRootPowers)) * relativeHeatMass Ω hfinite := by
    refine ⟨by simpa only [mul_assoc] using hcorner.1, ?_⟩
    exact (show ‖operatorTrace (P * M * F * P * L * P)‖ ≤ _ from hcorner.2).trans_eq (by ring)
  have he : markedCyclicLinearTerm P A b M f =
      D [fixedLowXXRootPowers, fixedLowXRootPowers] +
        D [fixedLowXRootPowers, fixedLowXXRootPowers] -
          D [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers] +
            P * M * F * P * L * P := by
    simp only [D, List.map_cons, List.map_nil, projectionWord, projectionFreeProduct, mul_one,
      markedCyclicLinearTerm, A, b, F, convexDampedNumerator, convexReference,
      threeWeightNumerator, threeWeightReference, letter, convexLowXLetter, symbolProjectionLetter,
      L, convexLowXDampedOperator, convexLowXOperator_symbol,
      mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
    noncomm_ring
  dsimp only
  rw [he]
  refine ⟨((h₁.1.add h₂.1).sub h₃.1).add h₄.1, ?_⟩
  rw [operatorTrace_add ((h₁.1.add h₂.1).sub h₃.1) h₄.1,
    operatorTrace_sub_traceClass (h₁.1.add h₂.1) h₃.1, operatorTrace_add h₁.1 h₂.1]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add h₁.2 h₂.2) h₃.2) h₄.2).trans_eq (by
        dsimp only [convexRetainedMarkedLinearTraceConstant, C]; ring))

end HighDimensionalNeumannPolya
