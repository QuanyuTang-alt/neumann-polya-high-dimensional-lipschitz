module

public import HighDimensionalNeumannPolya.ConvexRelativeTraceIncrement
public import HighDimensionalNeumannPolya.FrozenRadialBound
public import HighDimensionalNeumannPolya.DyadicTraceTelescope

/-!
Removal of the radial cutoff from the actual relative smooth trace.
The telescope is finite at each dimension because the cutoff eventually
equals one everywhere. Its tail estimate is uniform in the dimension,
domain, translation row and the other source parameters. The damping
parameter remains fixed and positive.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedRelativeSmoothTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℂ) : ℂ :=
  operatorTrace (cfc (fun z : ℂ => f z.re)
    (fixedDampedNumerator Ω ε a ha t l ht hl r hr τ hτ)) -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, f (fixedClassicalValue ε a t l r ξ)

theorem fixedLowXRelativeSmoothTrace_eq_fixed (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℂ)
    (hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R) :
    fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ f =
      fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ f := by
  simp only [fixedLowXRelativeSmoothTrace, fixedRelativeSmoothTrace,
    fixedLowXDampedNumerator_eq_untruncated Ω ε ha hδ hδt hl hR r hr τ hτ hbound,
    fixedLowXClassicalValue_eq_fixed ε a t l R r _ hbound]

theorem uniform_fixedRelativeSmoothTrace_radial_tail {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
              ∀ R : ℝ, ∀ hR : 1 ≤ R, a ≤ R → ∀ r : Point d,
                ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                  ‖fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ f -
                    fixedLowXRelativeSmoothTrace Ω ε a ha δ t l R
                      hδ hδt hl (by linarith) r hr τ hτ f‖ ≤
                    C * Real.exp (-(fullWeightExponent ε / 32) * R) *
                      relativeHeatMass Ω hfinite := by
  obtain ⟨C, D, hC, hinc⟩ := uniform_fixedLowXRelativeSmoothTrace_increment
    hf hcomp hf₀ hf' hf'' p hp q hq ε ha hδ τ hτ (T := T)
  let η := fullWeightExponent ε / 32
  have hη : 0 < η := div_pos (fullWeightExponent_pos ε) (by norm_num)
  have hden : 0 < 1 - Real.exp (-η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη))
  refine ⟨C / (1 - Real.exp (-η)), max D 4, div_nonneg hC hden.le, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR haR r hr
  have hdD : D ≤ d := (le_max_left D 4).trans hd
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hR0 : 0 ≤ R := by linarith
  let g (X : ℝ) := fixedLowXRelativeSmoothTrace Ω ε a ha δ t l (max X 0)
    hδ hδt hl (le_max_right X 0) r hr τ hτ f
  have hg (X : ℝ) (hX : 0 ≤ X) :
      g X = fixedLowXRelativeSmoothTrace Ω ε a ha δ t l X hδ hδt hl hX r hr τ hτ f := by
    simp only [g, max_eq_left hX]
  have hstep (k : ℕ) :
      ‖g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)‖ ≤
        C * Real.exp (-η * expandingDyadicRadius R k) * relativeHeatMass Ω hfinite := by
    have hk := expandingDyadicRadius_ge hR0 k
    have hk0 : 0 ≤ expandingDyadicRadius R k := hR0.trans hk
    have hs0 : 0 ≤ expandingDyadicRadius R (k + 1) :=
      hR0.trans (expandingDyadicRadius_ge hR0 (k + 1))
    rw [hg _ hs0, hg _ hk0]
    simpa only [expandingDyadicRadius_succ] using
      hinc d hdD Ω hfinite hpos t hδt htT l hl hl2
        (expandingDyadicRadius R k) (hR.trans hk) (haR.trans hk) r hr
  obtain ⟨n, hn⟩ := exists_nat_ge (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  have hnR : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ expandingDyadicRadius R n :=
    hn.trans ((le_add_of_nonneg_left hR0).trans (expandingDyadicRadius_ge_add hR n))
  have hn0 := hR0.trans (expandingDyadicRadius_ge hR0 n)
  have hfinal : g (expandingDyadicRadius R n) =
      fixedRelativeSmoothTrace Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ f := by
    rw [hg _ hn0]
    exact fixedLowXRelativeSmoothTrace_eq_fixed Ω ε ha hδ hδt hl hn0 r hr τ hτ f hnR
  have h := norm_dyadic_telescope_le g hC (relativeHeatMass_nonneg Ω hfinite hpos hd4)
    hη hR hstep n
  rw [hfinal, hg _ hR0] at h
  exact h.trans_eq (by dsimp only [η]; ring)

end HighDimensionalNeumannPolya
