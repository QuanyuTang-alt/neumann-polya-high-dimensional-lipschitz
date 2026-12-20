module

public import HighDimensionalNeumannPolya.UntruncatedSmoothDampingReplacement
public import HighDimensionalNeumannPolya.UntruncatedRelativeTraceBound

/-!
The literal squared-position relative smooth trace, with a uniform
heat-mass bound and a uniform comparison to every damping parameter in
the interval `(0, 1]`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedSquareRelativeSmoothTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (f : ℝ → ℂ) : ℂ :=
  operatorTrace (cfc (fun z : ℂ => f z.re) (fixedSquareNumerator Ω ε a ha t l ht hl r hr)) -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, f (fixedClassicalValue ε a t l r ξ)

theorem uniform_fixedRelativeSmoothTrace_damping_replacement {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 →
              ‖fixedSquareRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr f -
                fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ f‖ ≤
                  (τ : ℝ) * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, d₀, h⟩ := uniform_fixedSmoothTrace_damping_replacement hf hcomp hf₀ hf' ε ha hδ hδT
  refine ⟨K, hK, d₀, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ hτ1
  simpa only [fixedSquareRelativeSmoothTrace, fixedRelativeSmoothTrace, sub_sub_sub_cancel_right]
    using (h d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ hτ1).2.2

theorem uniform_fixedSquareNumerator_relative_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            IsTraceClass (cfc (fun z : ℂ => f z.re)
              (fixedSquareNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr)) ∧
              ‖fixedSquareRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr f‖ ≤
                K * relativeHeatMass Ω hfinite := by
  have hτ : (0 : ℝ≥0) < 1 := by norm_num
  obtain ⟨K, dk, hK, hk⟩ :=
    uniform_fixedDampedNumerator_relative_trace hf hcomp hf₀ hf' hf'' ε ha hδ hδT 1 hτ
  obtain ⟨L, hL, dl, hl⟩ := uniform_fixedSmoothTrace_damping_replacement hf hcomp hf₀ hf' ε ha hδ hδT
  refine ⟨L + K, add_nonneg hL hK, max dk dl, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl₀ hl2 r hr
  have h₁ := hk d ((le_max_left _ _).trans hd) Ω hfinite hpos t hδt htT l hl₀ hl2 r hr
  have h₂ := hl d ((le_max_right _ _).trans hd) Ω hfinite hpos t hδt htT l hl₀ hl2 r hr 1 hτ le_rfl
  have hdamp : ‖fixedSquareRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl₀ r hr f -
      fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl₀ r hr 1 hτ f‖ ≤
        L * relativeHeatMass Ω hfinite := by
    simpa only [fixedSquareRelativeSmoothTrace, fixedRelativeSmoothTrace,
      sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using h₂.2.2
  refine ⟨h₂.2.1, ?_⟩
  have he : fixedSquareRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl₀ r hr f =
      (fixedSquareRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl₀ r hr f -
        fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl₀ r hr 1 hτ f) +
        fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl₀ r hr 1 hτ f := by abel
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add hdamp h₁.2)).trans_eq (by ring)

end HighDimensionalNeumannPolya
