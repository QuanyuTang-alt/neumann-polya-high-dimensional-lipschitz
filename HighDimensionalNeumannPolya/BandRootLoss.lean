module

public import HighDimensionalNeumannPolya.GridSourceSquare
public import HighDimensionalNeumannPolya.CommRowIntegral

/-! The defect of the compressed, positive position coefficient. The
part of the row omitted by the momentum cutoff is charged to the
whole-space commutator, with no regularity assumption on the boundary
of the momentum band. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

variable {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ} {b : Point d → ℂ}

theorem band_support_integral (hc : Continuous f)
    (hs : ∀ x, x ∉ trialBand ε t → f x = 0) :
    Integrable (fun x => f x^2) ∧ (∫ x, f x^2) = ∫ x in trialBand ε t, f x^2 := by
  have he : (trialBand ε t).indicator (fun x => f x^2) = (fun x => f x^2) := by
    funext x
    by_cases hx : x ∈ trialBand ε t
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,hs x hx,zero_pow (by decide : 2 ≠ 0)]
  have hi : IntegrableOn (fun x => f x^2) (trialBand ε t) :=
    (hc.pow 2).continuousOn.integrableOn_compact (trialBand_compact ε t)
  have hh := hi.integrable_indicator (trialBand_measurable _ _)
  rw [he] at hh
  exact ⟨hh,by rw [← integral_indicator (trialBand_measurable ε t),he]⟩

theorem powerRow_cut (hs : ∀ x, x ∉ trialBand ε t → f x = 0)
    (hi : Integrable (Function.uncurry (powerRow b f)) (volume.prod volume))
    (hj : Integrable (Function.uncurry (commRow b f)) (volume.prod volume)) :
    (∫ z, powerRow b f z.1 z.2 ∂volume.prod volume) ≤
      bandIntegral ε t (powerRow b f) + commMass b f := by
  let A := trialBand (d:=d) ε t ×ˢ trialBand (d:=d) ε t
  let R := Function.uncurry (powerRow b f)
  have hm : MeasurableSet A := (trialBand_measurable _ _).prod (trialBand_measurable _ _)
  have h (z : Point d × Point d) : R z ≤ A.indicator R z + commRow b f z.1 z.2 := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      exact le_add_of_nonneg_right (commRow_nonneg _ _ _ _)
    rw [indicator_of_notMem hz,zero_add]
    by_cases hx : z.1 ∈ trialBand ε t
    · have hy := hs z.2 (fun h => hz ⟨hx,h⟩)
      simp only [R,Function.uncurry,powerRow,commRow,hy,sub_zero,le_refl]
    · have hu : R z = 0 := by
        change f z.1^2 * _ = _
        rw [hs z.1 hx,zero_pow (by decide : 2 ≠ 0),zero_mul]
      exact hu.le.trans (commRow_nonneg _ _ _ _)
  have ht := integral_mono hi ((hi.indicator hm).add hj) h
  simp only [Pi.add_apply] at ht
  rw [integral_add (hi.indicator hm) hj,integral_indicator hm] at ht
  exact ht

namespace GridSource

def bandLoss (C : GridSource d) (ε : ℝ≥0) (a t : ℝ) :=
  (∫ ξ in trialBand (d:=d) ε t, frozenRootSymbol ε a t ξ^2) * (∫ x, (C.p x).re) -
    bandIntegral ε t (powerRow C.p (frozenRootSymbol ε a t))

theorem bandLoss_le (C : GridSource d) (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    C.bandLoss ε a t ≤ (∫ ξ : Point d, frozenRootSymbol ε a t ξ^2) * C.price +
      commMass C.p (frozenRootSymbol ε a t) := by
  have hs (x : Point d) (hx : x ∉ trialBand ε t) := trialBand_root_zero ε ha t hx
  obtain ⟨hf,he⟩ := band_support_integral (trialRoot_continuous _ _ _) hs
  let m := spatialCutoffPositionSymbol C.cut
  have hh := powerRow_cut hs
    (powerRow_integrable (integrableDensity_fourier_sq_mass m C.int_p).1 hf)
    (commRow_integrable_bound m C.int_p C.p_real (trialRoot_continuous _ _ _) hf).1
  rw [powerRow_integral m C.int_p hf] at hh
  have hu := mul_le_mul_of_nonneg_left C.p_defect_le
    (integral_nonneg (μ:=volume) (fun ξ : Point d => sq_nonneg (frozenRootSymbol ε a t ξ)))
  change _ * (∫ x, ‖C.p x‖^2) ≤ bandIntegral ε t
    (powerRow C.p (frozenRootSymbol ε a t)) + commMass C.p (frozenRootSymbol ε a t) at hh
  rw [bandLoss,← he]
  linarith only [hu,hh]

end GridSource
end HighDimensionalNeumannPolya
