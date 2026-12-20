module

public import HighDimensionalNeumannPolya.SmoothMarkedSourceTrace
public import HighDimensionalNeumannPolya.SourceRadialMarkContinuity

/-!
The smooth approximation limit for every genuine source word. The
original Lipschitz mark obeys the same dimension-independent constant
as its smooth approximations.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem lipschitzMarkedSourceTrace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (f : ℝ → ℝ) (η b K : ℝ≥0)
    (hb : ∀ s, |f s| ≤ (η : ℝ) * b) (hK : LipschitzWith (η * K) f)
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (f (shellX d 0 ξ) : ℂ))
    (us : List CompactRadialProfile) (a q : SourceRadialLetter) (as : List SourceRadialLetter)
    {v t T : ℝ} (hs : ∀ x ∈ a :: q :: as, x.weight ∈ us)
    (hu : ∀ u ∈ us, v + u.radius ≤ t) (hC : v + (radialEndpointCutoff us).radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖sourceRadialMarkedRelativeTrace Ω v τ hτ m (a :: q :: as)‖ ≤
      η * smoothMarkedSourceTraceConstant T τ b K us a (q :: as) *
        relativeHeatMass Ω hfinite := by
  apply le_of_forall_pos_le_add
  intro e he
  let C := sourceRadialMarkContinuityConstant Ω v τ hτ (a :: q :: as)
  have hCn : 0 ≤ C := sourceRadialMarkContinuityConstant_nonneg Ω v hτ _
  let D : ℝ := (η : ℝ) * K * C
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let δ := e / (D + 1)
  have hδ : 0 < δ := div_pos he (by positivity)
  obtain ⟨g, hg, hgK, hgb, hgf⟩ := smoothBoundedLipschitzApproximation hK hb hδ
  let n : BoundedSymbol (Point d) :=
    radialWeightSymbol g hg.continuous.measurable (η * b)
      (fun s => by simpa only [NNReal.coe_mul] using hgb s) 0
  have hn (ξ : Point d) : n.symbol ξ = (g (shellX d 0 ξ) : ℂ) := rfl
  have hdif (ξ : Point d) : ‖m.symbol ξ - n.symbol ξ‖ ≤ (η : ℝ) * K * δ := by
    rw [hm ξ, hn ξ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    simpa only [NNReal.coe_mul] using hgf (shellX d 0 ξ)
  have hcont := sourceRadialMarkedRelativeTrace_sub_norm_le Ω hfinite v hτ m n (a :: q :: as)
    (by simp only [List.length_cons]; omega) ⟨(η : ℝ) * K * δ, by positivity⟩ hdif
  have hsmooth := smoothMarkedSourceTrace_le Ω hfinite hpos hd g hg η b K
    hgb hgK n hn us a q as hs hu hC ht htT hp hτ
  have herr : (η : ℝ) * K * δ * C ≤ e := by
    have hden : 0 < D + 1 := by positivity
    have hval : δ * (D + 1) = e := div_mul_cancel₀ e (ne_of_gt hden)
    have hδ' := hδ.le
    have hc : δ * D ≤ e := by nlinarith only [hval, hδ']
    convert hc using 1
    dsimp only [D]
    ring
  have hnorm := (norm_le_norm_sub_add _ _).trans (add_le_add hcont hsmooth)
  exact hnorm.trans (by
    change (η : ℝ) * K * δ * C +
      (η : ℝ) * smoothMarkedSourceTraceConstant T τ b K us a (q :: as) *
        relativeHeatMass Ω hfinite ≤ _
    linarith only [herr])

end HighDimensionalNeumannPolya
