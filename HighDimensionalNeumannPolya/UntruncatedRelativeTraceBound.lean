module

public import HighDimensionalNeumannPolya.UntruncatedRelativeTrace
public import HighDimensionalNeumannPolya.LowXRelativeTrace

/-!
A uniform bound on the literal untruncated relative smooth trace.
Trace class follows by exact identification with a finite cutoff.
No estimate needed for this conclusion is assumed as a premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_fixedDampedNumerator_relative_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, ∃ d₀ : ℕ, 0 ≤ K ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                IsTraceClass (cfc (fun z : ℂ => f z.re)
                  (fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ)) ∧
                  ‖fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ f‖ ≤
                    K * relativeHeatMass Ω hfinite := by
  obtain ⟨p, _, hp, _⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨q, _, hq, _⟩ := smoothDerivative_bounded_lipschitz hfd hcomp.deriv
  obtain ⟨C, Dt, hC, htail⟩ := uniform_fixedRelativeSmoothTrace_radial_tail
    hf hcomp hf₀ hf' hf'' p hp q hq ε ha hδ τ hτ (T := T)
  obtain ⟨p₀, _, Dr, hrel⟩ := uniform_fixedLowXDampedNumerator_relative_trace
    hf hcomp hf₀ hf' ε ha hδ hδT
  let R₀ := max (1 : ℝ) a
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hR₀0 : 0 ≤ R₀ := zero_le_one.trans hR₀
  have haR₀ : a ≤ R₀ := le_max_right _ _
  let K := fixedLowXRelativeTraceConstant ε a ha δ T R₀ p₀ f +
    C * Real.exp (-(fullWeightExponent ε / 32) * R₀)
  have hK : 0 ≤ K := add_nonneg
    (fixedLowXRelativeTraceConstant_nonneg ε ha hδ (hδ.le.trans hδT) hR₀0 p₀ f)
    (mul_nonneg hC (Real.exp_pos _).le)
  refine ⟨K, max Dt Dr, hK, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hdDt : Dt ≤ d := (le_max_left Dt Dr).trans hd
  have hdDr : Dr ≤ d := (le_max_right Dt Dr).trans hd
  let S := max R₀ (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  have hS : 0 ≤ S := hR₀0.trans (le_max_left _ _)
  have hc := (hrel d hdDr Ω hfinite hpos t hδt htT l hl hl2 S hS r hr τ hτ).1
  have hident := fixedLowXDampedNumerator_eq_untruncated Ω ε ha hδ hδt hl hS r hr
    τ hτ (le_max_right R₀ _)
  rw [hident] at hc
  have ht := htail d hdDt Ω hfinite hpos t hδt htT l hl hl2 R₀ hR₀ haR₀ r hr
  have hr₀ := (hrel d hdDr Ω hfinite hpos t hδt htT l hl hl2 R₀ hR₀0 r hr τ hτ).2
  change ‖fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R₀ hδ hδt hl hR₀0 r hr τ hτ f‖ ≤
    fixedLowXRelativeTraceConstant ε a ha δ T R₀ p₀ f * relativeHeatMass Ω hfinite at hr₀
  have htri := norm_add_le
    (fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ f -
      fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R₀ hδ hδt hl hR₀0 r hr τ hτ f)
    (fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R₀ hδ hδt hl hR₀0 r hr τ hτ f)
  rw [sub_add_cancel] at htri
  refine ⟨hc, (htri.trans (add_le_add ht hr₀)).trans_eq ?_⟩
  dsimp only [K]
  ring

end HighDimensionalNeumannPolya
