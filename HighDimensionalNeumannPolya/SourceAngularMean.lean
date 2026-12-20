module

public import HighDimensionalNeumannPolya.ClippedRadialMarkControls
public import HighDimensionalNeumannPolya.LipschitzMarkedSourceTrace
public import HighDimensionalNeumannPolya.SourceRadialScalarTransport

/-!
Actual angular mean replacement for every literal source word with at
least two kernels. The domain-independent error is O(B / sqrt(d)).
The threshold precedes every domain, allowed shift and angular profile.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def sourceAngularMeanConstant (V : ℝ) (τ K ε : ℝ≥0)
    (x y : SourceRadialLetter) (xs : List SourceRadialLetter) : ℝ :=
  smoothMarkedSourceTraceConstant (sourceRadialTransportShell V (x :: y :: xs)) τ
    (angularMarkValueControl K ε) (angularMarkLipschitzControl K ε)
      (sourceRadialTransportProfileList (x :: y :: xs)) x (y :: xs)

theorem sourceAngularMeanConstant_nonneg (V : ℝ) (τ K ε : ℝ≥0)
    (x y : SourceRadialLetter) (xs : List SourceRadialLetter) :
    0 ≤ sourceAngularMeanConstant V τ K ε x y xs :=
  smoothMarkedSourceTraceConstant_nonneg _ _ _ _ _ _ _

theorem uniform_sourceAngularMean {V : ℝ} (hV : 0 ≤ V)
    (K ε : ℝ≥0) (x y : SourceRadialLetter) (xs : List SourceRadialLetter)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, LipschitzWith K a →
            ∀ v : ℝ, |v| ≤ V →
              ‖(∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a (x :: y :: xs) U
                ∂frameAverage d) -
                  (gaussianAngularMean ε r a : ℂ) *
                    sourceRadialRelativeTrace Ω v τ hτ x y xs‖ ≤
                      (sourceAngularMeanConstant V τ K ε x y xs / Real.sqrt d) *
                        relativeHeatMass Ω hfinite := by
  let T := sourceRadialTransportShell V (x :: y :: xs)
  let us := sourceRadialTransportProfileList (x :: y :: xs)
  have hT : 0 ≤ T := sourceRadialTransportShell_nonneg hV _
  obtain ⟨DB, hDB⟩ := uniform_clippedRadialAngularMark_band
    (show 0 ≤ (x.weight.radius : ℝ) + V by positivity)
  obtain ⟨DT, hDT⟩ := exists_nat_ge (4 * T)
  refine ⟨max DB (max DT 4), (le_max_right DT 4).trans (le_max_right _ _), ?_⟩
  intro d hd Ω hfinite hpos r hr a ha v hv
  have hd4 : 4 ≤ d := (le_max_right DT 4).trans ((le_max_right DB (max DT 4)).trans hd)
  have hdb := hDB d ((le_max_left DB (max DT 4)).trans hd)
  have hdd : (DT : ℝ) ≤ d := by
    exact_mod_cast (le_max_left DT 4).trans ((le_max_right DB (max DT 4)).trans hd)
  have hp : 2 * |T| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg hT]
    linarith only [hDT, hdd]
  have hs : ∀ q ∈ x :: y :: xs, q.weight ∈ us := by
    intro q hq
    exact (sourceRadialTransportProfileList_mem _ q hq).1
  have hu := sourceRadialTransportShell_profiles hv (x :: y :: xs)
  let H := (x.weight.radius : ℝ) + V
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let m := clippedRadialAngularSymbol hdb.1 ε r a K ha hr H hH hdb.2.1 hdb.2.2
  have hc := clippedRadialAngularMark_smallControls hdb.1 ε r a K ha hr hH hdb.2.1 hdb.2.2
  have h := lipschitzMarkedSourceTrace_le Ω hfinite hpos hd4
    (clippedRadialAngularMark ε r a H) (angularMarkSmallFactor d)
      (angularMarkValueControl K ε) (angularMarkLipschitzControl K ε) hc.1 hc.2 m
        (fun _ => rfl) us x y xs hs hu.1 hu.2 hT le_rfl hp hτ
  rw [integral_sourceRadialAngular_error_eq_clipped Ω hfinite hdb.1 ε r a K ha hr
    x y xs hV hv hdb.2.1 hdb.2.2 hτ]
  exact h.trans_eq (by
    change (1 / Real.sqrt (d : ℝ)) *
      smoothMarkedSourceTraceConstant T τ (angularMarkValueControl K ε)
        (angularMarkLipschitzControl K ε) us x (y :: xs) * relativeHeatMass Ω hfinite =
      (smoothMarkedSourceTraceConstant T τ (angularMarkValueControl K ε)
        (angularMarkLipschitzControl K ε) us x (y :: xs) / Real.sqrt d) *
          relativeHeatMass Ω hfinite
    ring)

theorem uniform_sourceAngularMean_smallError {V : ℝ} (hV : 0 ≤ V)
    (K ε : ℝ≥0) (x y : SourceRadialLetter) (xs : List SourceRadialLetter)
    (τ : ℝ≥0) (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, LipschitzWith K a →
            ∀ v : ℝ, |v| ≤ V →
              ‖(∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a (x :: y :: xs) U
                ∂frameAverage d) -
                  (gaussianAngularMean ε r a : ℂ) *
                    sourceRadialRelativeTrace Ω v τ hτ x y xs‖ ≤
                      δ * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD4, hD⟩ := uniform_sourceAngularMean hV K ε x y xs τ hτ
  let C := sourceAngularMeanConstant V τ K ε x y xs
  have hC : 0 ≤ C := sourceAngularMeanConstant_nonneg _ _ _ _ _ _ _
  obtain ⟨Dδ, hDδ⟩ := exists_nat_ge ((C / δ) ^ 2)
  refine ⟨max D Dδ, ?_⟩
  intro d hd Ω hfinite hpos r hr a ha v hv
  have hdD := (le_max_left D Dδ).trans hd
  have hd4 := hD4.trans hdD
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdd : (Dδ : ℝ) ≤ d := by exact_mod_cast (le_max_right D Dδ).trans hd
  have hs : C / δ ≤ Real.sqrt d := by
    have he := Real.sq_sqrt hd'.le
    have hn := Real.sqrt_nonneg (d : ℝ)
    have hsq := hDδ.trans hdd
    nlinarith only [he, hn, hsq, div_nonneg hC hδ.le]
  have hb : C / Real.sqrt d ≤ δ := by
    have h := (div_le_iff₀ hδ).mp hs
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hd')).mpr (by linarith only [h])
  exact (hD d hdD Ω hfinite hpos r hr a ha v hv).trans
    (mul_le_mul_of_nonneg_right hb (relativeHeatMass_nonneg Ω hfinite hpos hd4))

end HighDimensionalNeumannPolya
