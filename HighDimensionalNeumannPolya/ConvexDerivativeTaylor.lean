module

public import HighDimensionalNeumannPolya.ConvexSignedTaylor

/-!
The exterior weight is the literal parameter derivative of the free
reference. Its signed marked decomposition supplies the linear term,
and its actual high support supplies the quadratic Taylor term.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem markedCyclicLinearTerm_smul (P A b M : H →L[ℂ] H) (f : ℝ → ℂ) (z : ℂ) :
    markedCyclicLinearTerm P A b (z • M) f = z • markedCyclicLinearTerm P A b M f := by
  simp only [markedCyclicLinearTerm, mul_smul_comm, smul_mul_assoc, smul_sub]

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def convexDerivativeLinearTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  4 * convexRetainedMarkedLinearTraceConstant ε a ha δ T R .highX
      convexDerivativeQuadraticPowers q f +
    3 * convexRetainedMarkedLinearTraceConstant ε a ha δ T R .highX
      convexDerivativeQuarticPowers q f

theorem convexDerivativeSymbol_bound (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ((convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).bound : ℝ) =
      convexDerivativeNormBound δ R := by
  change |(4 : ℝ)| * fixedProductLowXBound δ (2 * R) convexDerivativeQuadraticPowers.powers +
    |(3 : ℝ)| * fixedProductLowXBound δ (2 * R) convexDerivativeQuarticPowers.powers = _
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), convexDerivativeNormBound]

theorem convexDampedNumerator_derivative_linear_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
    let M := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    IsTraceClass (markedCyclicLinearTerm P A b M f) ∧
      ‖operatorTrace (markedCyclicLinearTerm P A b M f)‖ ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexDerivativeLinearTraceConstant ε a ha δ T R q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  have hH : 0 ≤ 2 * (R - 1) := by linarith only [hR]
  let P := positionProjection Ω
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
  let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
  let M (z : ConvexRetainedPowers) :=
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R s .highX (2 * (R - 1)) z).operator volume
  have h₁ := convexDampedNumerator_marked_linear_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR0 hs hs1 hp r hr .highX hH convexDerivativeQuadraticPowers τ hτ
  have h₂ := convexDampedNumerator_marked_linear_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR0 hs hs1 hp r hr .highX hH convexDerivativeQuarticPowers τ hτ
  dsimp only
  rw [convexDerivativeSymbol_marked_decomposition ε ha hδ hδt hl hR0 hs hs1 r hr,
    markedCyclicLinearTerm_sub, markedCyclicLinearTerm_smul, markedCyclicLinearTerm_smul]
  refine ⟨(h₁.1.smul 4).sub (h₂.1.smul 3), ?_⟩
  rw [operatorTrace_sub_traceClass (h₁.1.smul 4) (h₂.1.smul 3),
    operatorTrace_smul h₁.1, operatorTrace_smul h₂.1]
  have hn4 : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
  have hn3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, hn4, hn3]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by norm_num : (0 : ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left h₂.2 (by norm_num : (0 : ℝ) ≤ 3))).trans_eq
      (by dsimp only [convexDerivativeLinearTraceConstant]; ring)

def convexDerivativeTaylorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (τ : ℝ≥0) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  smoothTraceFourierConstant f *
    ((Real.sqrt (convexDerivativeNormBound δ R) / Real.sqrt a) *
      convexHighXRootDefectConstant ε a ha δ T R (2 * (R - 1)) τ) ^ 2 +
    fixedProductMarkGain ε .highX (2 * (R - 1)) *
      convexDerivativeLinearTraceConstant ε a ha δ T R q f

theorem convexDampedNumerator_derivative_taylor_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (haR : a ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let M := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    IsTraceClass (P * M * P * cfc (fun z : ℂ => f z.re) A * P) ∧
      ‖operatorTrace (P * M * P * cfc (fun z : ℂ => f z.re) A * P) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, (convexClassicalDerivative ε a t l R s r ξ : ℂ) *
            f (convexClassicalValue ε a t l R s r ξ)‖ ≤
        convexDerivativeTaylorConstant ε a ha δ T R τ q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  let m := convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr
  have hH : 0 ≤ 2 * (R - 1) := by linarith only [hR]
  have hHeq : 2 * (R - 1) / 2 + 1 = R := by ring
  have hm (ξ : Point d) : (m.symbol ξ).im = 0 := by
    rw [convexDerivativeSymbol_value ε ha hδ hδt hl hR0 hs hs1 r hr]
    exact Complex.ofReal_im _
  have hx (ξ : Point d) (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 2 * (R - 1) / 2 + 1) :
      m.symbol ξ = 0 := by
    rw [hHeq] at hξ
    exact convexDerivativeSymbol_high_supported ε ha hδ hδt hl hR0 hs hs1 r hr ξ hξ.le
  have h := convexDampedNumerator_highX_signed_taylor hf hcomp hf₀ hf' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR0 hs hs1 hH (hHeq.symm ▸ haR) hp r hr τ hτ m hm
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
    (convexDerivativeSymbol_supported ε ha hδ hδt hl hR0 hs hs1 r hr) hx
  have hlinear := convexDampedNumerator_derivative_linear_trace_bound hf hcomp hf' q hq Ω hfinite hpos
    hd ε ha hδ hδt htT hl hl2 hR hs hs1 hp r hr τ hτ
  dsimp only
  refine ⟨h.1, ?_⟩
  have hval (ξ : Point d) : m.symbol ξ = (convexClassicalDerivative ε a t l R s r ξ : ℂ) :=
    convexDerivativeSymbol_value ε ha hδ hδt hl hR0 hs hs1 r hr ξ
  have hbound := convexDerivativeSymbol_bound ε ha hδ hδt hl hR0 hs hs1 r hr
  have hn := (norm_le_norm_sub_add _ _).trans (add_le_add h.2.2 hlinear.2)
  simp only [hval] at hn
  exact hn.trans_eq (by rw [hbound]; dsimp only [convexDerivativeTaylorConstant]; ring)

end HighDimensionalNeumannPolya
