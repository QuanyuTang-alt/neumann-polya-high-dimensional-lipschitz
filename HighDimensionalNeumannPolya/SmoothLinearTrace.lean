module

public import HighDimensionalNeumannPolya.MultiplierFunctionalCalculus
public import HighDimensionalNeumannPolya.LinearTraceRegularization
public import Mathlib.Analysis.Calculus.MeanValue

/-!
The cross-channel linear trace for the actual smooth derivative `f'(m)`.
All boundedness and Lipschitz constants follow from smoothness and
compact support. The regularization scale is uniform in the domain,
dimension and shell shift.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellTestSymbol_cfc {g : ℝ → ℂ} (hg : Continuous g) (b : ℝ≥0)
    (hgb : ∀ x, ‖g x‖ ≤ b) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    cfc (fun z : ℂ => g z.re) (edgeShellMultiplier (d := d) h hk t .numerator) =
      (shellTestSymbol g hg.measurable b hgb h hk t).operator volume := by
  apply BoundedSymbol.cfc_eq_of_symbol_eq
    (shellProfileSymbol (edgeProfile k .numerator) (edgeProfileConstant C .numerator)
      (edgeProfileDegree .numerator) (h.profiles .numerator)
      (by unfold edgeProfile; fun_prop) t)
    (shellTestSymbol g hg.measurable b hgb h hk t)
    (fun z : ℂ => g z.re) (hg.comp Complex.continuous_re)
  intro ξ
  simp only [shellTestSymbol, shellProfileSymbol, Complex.ofReal_re]

theorem smoothDerivative_bounded_lipschitz {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) :
    ∃ b L : ℝ≥0, (∀ x, ‖deriv f x‖ ≤ b) ∧
      ∀ x y, ‖deriv f x - deriv f y‖ ≤ (L : ℝ) * |x - y| := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' := (contDiff_infty_iff_deriv.mp hf').2
  obtain ⟨b₀, hb₀⟩ := hcomp.exists_bound_of_continuous hf'.continuous
  obtain ⟨L₀, hL₀⟩ := hcomp.deriv.exists_bound_of_continuous hf''.continuous
  let b : ℝ≥0 := ⟨max b₀ 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  refine ⟨b, L, fun x => (hb₀ x).trans (le_max_left _ _), ?_⟩
  intro x y
  have h :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (C := (L : ℝ))
      (fun z _ => (contDiff_infty_iff_deriv.mp hf').1.differentiableAt)
      (fun z _ => (hL₀ z).trans (le_max_left _ _))
      (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

def smoothCrossLinearTerm (Ω : Opens (Point d)) (f : ℝ → ℂ)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  crossChannelProduct (positionProjection Ω)
    (cfc (fun z : ℂ => deriv f z.re) (edgeShellMultiplier h hk t .numerator))
    (edgeShellMultiplier h hk t .numerator)

theorem smoothCrossLinearTerm_eq (Ω : Opens (Point d)) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (b : ℝ≥0) (hb : ∀ x, ‖deriv f x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    smoothCrossLinearTerm Ω f h hk t =
      shellCrossLinearTerm Ω (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable
        b hb h hk t := by
  rw [smoothCrossLinearTerm, shellTestSymbol_cfc (contDiff_infty_iff_deriv.mp hf).2.continuous b hb]
  rfl

theorem smoothCrossLinearTerm_trace_heat_le {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (d : ℕ) (_hd : 4 ≤ d) (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
        (_hpos : 0 < volume (Ω : Set (Point d)))
        (k : ℝ → ℝ) (C : ℝ) (h : HasEdgeBounds k C 0) (hk : Measurable k),
        ∀ (t : ℝ) (_ht : 0 ≤ t) (_ht1 : t ≤ 1),
          IsTraceClass (smoothCrossLinearTerm Ω f h hk t) ∧
          ‖operatorTrace (smoothCrossLinearTerm Ω f h hk t)‖ ≤
            L * shellNumeratorCommutatorHeatConstant C * relativeHeatMass Ω hfinite := by
  obtain ⟨b, L, hb, hLip⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro d hd Ω hfinite hpos k C h hk t ht ht1
  rw [smoothCrossLinearTerm_eq Ω hf b hb h hk t]
  exact ⟨shellCrossLinearTerm_isTraceClass Ω hfinite hpos hd _ b hb L.coe_nonneg hLip h hk ht ht1,
    shellCrossLinearTerm_trace_heat_le Ω hfinite hpos hd _ b hb L.coe_nonneg hLip h hk ht ht1⟩

theorem smoothCrossLinearTerm_uniform_relative_convergence {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    {β : ℝ} (hβ : 0 < β) (hzero : ∀ y, y ≤ β → deriv f y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ) (_hd : 4 ≤ d) (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
        (_hpos : 0 < volume (Ω : Set (Point d))),
        ∀ (t : ℝ) (_ht : 0 ≤ t) (_ht1 : t ≤ 1)
          (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (smoothCrossLinearTerm Ω f (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t) -
            operatorTrace (smoothCrossLinearTerm Ω f sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  obtain ⟨b, L, hb, hLip⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := shellCrossLinearTerm_uniform_relative_convergence
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable b hb L.coe_nonneg hLip
      hβ hzero ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  rw [smoothCrossLinearTerm_eq Ω hf b hb, smoothCrossLinearTerm_eq Ω hf b hb]
  exact hconv d hd Ω hfinite hpos t ht ht1 a ha haδ

end HighDimensionalNeumannPolya
