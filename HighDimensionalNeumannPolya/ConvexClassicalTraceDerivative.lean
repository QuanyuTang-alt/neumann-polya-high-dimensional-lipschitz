module

public import HighDimensionalNeumannPolya.ConvexSmoothTraceDerivative
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Differentiation of the actual classical phase-space integral. Compact
frequency support and joint continuity supply domination on a genuine
neighborhood of every interpolation parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal ContDiff Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem hasDerivAt_supported_compact_integral
    {F G : ℝ → Point d → ℂ} {K : Set (Point d)}
    (hK : IsCompact K) (hF : Continuous F.uncurry) (hG : Continuous G.uncurry)
    (hder : ∀ x ξ, HasDerivAt (fun y => F y ξ) (G x ξ) x)
    (hsuppF : ∀ x ξ, ξ ∉ K → F x ξ = 0)
    (hsuppG : ∀ x ξ, ξ ∉ K → G x ξ = 0) (s : ℝ) :
    HasDerivAt (fun x => ∫ ξ, F x ξ) (∫ ξ, G s ξ) s := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (s := Icc (s - 1) (s + 1) ×ˢ K) hG.continuousOn
  have hFx (x : ℝ) : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  have hGx (x : ℝ) : Continuous (G x) := hG.comp (continuous_const.prodMk continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := F) (F' := G) (bound := fun _ => B)
    (s := Ioo (s - 1) (s + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x => (hFx x).aestronglyMeasurable)
    ((hFx s).continuousOn.integrableOn_compact hK) (hGx s).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξ x hx
      exact hB (x, ξ) ⟨⟨hx.1.le, hx.2.le⟩, hξ⟩)
    (integrableOn_const hK.measure_lt_top.ne) (Eventually.of_forall fun ξ x _ => hder x ξ)
  have eF (x : ℝ) : (∫ ξ in K, F x ξ) = ∫ ξ, F x ξ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hsuppF x)
  have eG : (∫ ξ in K, G s ξ) = ∫ ξ, G s ξ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hsuppG s)
  simpa only [eF, eG] using h.2

theorem continuous_convexClassicalValue (ε : ℝ≥0) {a t l R : ℝ}
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    Continuous (fun y : ℝ × Point d => convexClassicalValue ε a t l R y.1 r y.2) := by
  have hX : Continuous (fun y : ℝ × Point d => frozenXSymbol ε ((d : ℝ) / 2) t y.2) :=
    (frozenXSymbol_continuous ε ((d : ℝ) / 2) t).comp continuous_snd
  have hroot : Continuous (fun y : ℝ × Point d => frozenRootSymbol ε a t y.2) :=
    ((FrozenTrial.cutoffRoot_continuous a).comp
    (frozenXSymbol_continuous ε ((d : ℝ) / 2) t)).comp continuous_snd
  have hinv : Continuous (fun y : ℝ × Point d => frozenInverseSymbol ε ((d : ℝ) / 2) t l r y.2) :=
    (frozenInverseSymbol_continuous ε ((d : ℝ) / 2) t l ht hl r hr).comp continuous_snd
  have hρ : Continuous (fun y : ℝ × Point d =>
      radialCutoffInterpolation R y.1 (frozenXSymbol ε ((d : ℝ) / 2) t y.2)) := by
    unfold radialCutoffInterpolation radialRetainedCutoff
    fun_prop
  change Continuous (fun y : ℝ × Point d =>
    2 * frozenXSymbol ε ((d : ℝ) / 2) t y.2 * frozenRootSymbol ε a t y.2 ^ 2 *
      frozenInverseSymbol ε ((d : ℝ) / 2) t l r y.2 ^ 2 *
        radialCutoffInterpolation R y.1 (frozenXSymbol ε ((d : ℝ) / 2) t y.2) ^ 2 -
    frozenRootSymbol ε a t y.2 ^ 4 * frozenInverseSymbol ε ((d : ℝ) / 2) t l r y.2 ^ 2 *
      radialCutoffInterpolation R y.1 (frozenXSymbol ε ((d : ℝ) / 2) t y.2) ^ 3)
  exact (((continuous_const.mul hX).mul (hroot.pow 2)).mul (hinv.pow 2)).mul
    (hρ.pow 2) |>.sub (((hroot.pow 4).mul (hinv.pow 2)).mul (hρ.pow 3))

theorem continuous_convexClassicalDerivative (ε : ℝ≥0) {a t l R : ℝ}
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    Continuous (fun y : ℝ × Point d => convexClassicalDerivative ε a t l R y.1 r y.2) := by
  have hX : Continuous (fun y : ℝ × Point d => frozenXSymbol ε ((d : ℝ) / 2) t y.2) :=
    (frozenXSymbol_continuous ε ((d : ℝ) / 2) t).comp continuous_snd
  have hroot : Continuous (fun y : ℝ × Point d => frozenRootSymbol ε a t y.2) :=
    ((FrozenTrial.cutoffRoot_continuous a).comp
    (frozenXSymbol_continuous ε ((d : ℝ) / 2) t)).comp continuous_snd
  have hinv : Continuous (fun y : ℝ × Point d => frozenInverseSymbol ε ((d : ℝ) / 2) t l r y.2) :=
    (frozenInverseSymbol_continuous ε ((d : ℝ) / 2) t l ht hl r hr).comp continuous_snd
  have hρ : Continuous (fun y : ℝ × Point d =>
      radialCutoffInterpolation R y.1 (frozenXSymbol ε ((d : ℝ) / 2) t y.2)) := by
    unfold radialCutoffInterpolation radialRetainedCutoff
    fun_prop
  have hΔ : Continuous (fun y : ℝ × Point d =>
      radialCutoffIncrement R (frozenXSymbol ε ((d : ℝ) / 2) t y.2)) := by
    unfold radialCutoffIncrement radialRetainedCutoff
    fun_prop
  change Continuous (fun y : ℝ × Point d =>
    4 * frozenXSymbol ε ((d : ℝ) / 2) t y.2 * frozenRootSymbol ε a t y.2 ^ 2 *
      frozenInverseSymbol ε ((d : ℝ) / 2) t l r y.2 ^ 2 *
        radialCutoffInterpolation R y.1 (frozenXSymbol ε ((d : ℝ) / 2) t y.2) *
          radialCutoffIncrement R (frozenXSymbol ε ((d : ℝ) / 2) t y.2) -
    3 * frozenRootSymbol ε a t y.2 ^ 4 * frozenInverseSymbol ε ((d : ℝ) / 2) t l r y.2 ^ 2 *
      radialCutoffInterpolation R y.1 (frozenXSymbol ε ((d : ℝ) / 2) t y.2) ^ 2 *
        radialCutoffIncrement R (frozenXSymbol ε ((d : ℝ) / 2) t y.2))
  exact ((((continuous_const.mul hX).mul (hroot.pow 2)).mul (hinv.pow 2)).mul hρ).mul hΔ
    |>.sub ((((continuous_const.mul (hroot.pow 4)).mul (hinv.pow 2)).mul (hρ.pow 2)).mul hΔ)

theorem convexClassicalValue_supported (ε : ℝ≥0) {a t l R : ℝ}
    (ha : 0 < a) (r ξ : Point d) (s : ℝ)
    (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
    convexClassicalValue ε a t l R s r ξ = 0 ∧
      convexClassicalDerivative ε a t l R s r ξ = 0 := by
  have hk := frozenRootSymbol_zero ha ε t ξ
    (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ hξ)
  simp only [convexClassicalValue, convexClassicalDerivative, hk,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), mul_zero, zero_mul, sub_self, and_self]

theorem hasDerivAt_convexClassical_smooth_integral {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0)
    (ε : ℝ≥0) {a t l R : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (s : ℝ) :
    HasDerivAt (fun x => ∫ ξ, f (convexClassicalValue ε a t l R x r ξ))
      (∫ ξ, (convexClassicalDerivative ε a t l R s r ξ : ℂ) *
        deriv f (convexClassicalValue ε a t l R s r ξ)) s := by
  have hc := continuous_convexClassicalValue ε (a := a) (R := R) ht hl r hr
  have hd := continuous_convexClassicalDerivative ε (a := a) (R := R) ht hl r hr
  refine hasDerivAt_supported_compact_integral
    (F := fun x ξ => f (convexClassicalValue ε a t l R x r ξ))
    (G := fun x ξ => (convexClassicalDerivative ε a t l R x r ξ : ℂ) *
      deriv f (convexClassicalValue ε a t l R x r ξ))
    (K := Metric.closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
    (isCompact_closedBall _ _) (hf.continuous.comp hc)
    ((Complex.continuous_ofReal.comp hd).mul
      ((contDiff_infty_iff_deriv.mp hf).2.continuous.comp hc)) ?_ ?_ ?_ s
  · intro x ξ
    have h := (((contDiff_infty_iff_deriv.mp hf).1.differentiableAt.hasDerivAt).scomp x
      (hasDerivAt_convexClassicalValue ε a t l R x r ξ))
    change HasDerivAt (fun y => f (convexClassicalValue ε a t l R y r ξ)) _ x at h
    simpa only [Complex.real_smul] using h
  · intro x ξ hξ
    have hs := (convexClassicalValue_supported ε (l := l) (R := R) ha r ξ x
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)).1
    rw [hs, hf₀]
  · intro x ξ hξ
    have hs := (convexClassicalValue_supported ε (l := l) (R := R) ha r ξ x
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)).2
    rw [hs, Complex.ofReal_zero, zero_mul]

theorem hasDerivAt_convexRelative_smooth_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    let hR0 : 0 ≤ R := (by linarith)
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re) (A x)) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, f (convexClassicalValue ε a t l R x r ξ))
      (operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) *
        convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, (convexClassicalDerivative ε a t l R s r ξ : ℂ) *
            deriv f (convexClassicalValue ε a t l R s r ξ)) s := by
  have htrace := hasDerivAt_convexDampedNumerator_smooth_trace hf hcomp hf₀ hf'
    Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hp r hr τ hτ s
  have hclassic := hasDerivAt_convexClassical_smooth_integral hf hf₀ ε (R := R) ha
    (hδ.trans_le hδt) hl r hr s
  exact htrace.sub (hclassic.const_mul (domainVolume (Ω : Set (Point d)) : ℂ))

end HighDimensionalNeumannPolya
