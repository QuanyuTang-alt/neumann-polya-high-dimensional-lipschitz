module

public import HighDimensionalNeumannPolya.SourceRadialAngularAverage

/-!
A globally small Lipschitz angular mean mark. Clipping leaves every
retained radial value unchanged. The value and Lipschitz constants
are derived from the actual sphere/Gaussian coupling, not assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def radialBandClip (H s : ℝ) : ℝ := max (-H) (min H s)

theorem radialBandClip_mem {H : ℝ} (hH : 0 ≤ H) (s : ℝ) :
    radialBandClip H s ∈ Icc (-H) H := by
  exact ⟨le_max_left _ _, max_le (by linarith only [hH]) (min_le_left _ _)⟩

theorem radialBandClip_eq {H s : ℝ} (hs : |s| ≤ H) : radialBandClip H s = s := by
  rw [radialBandClip, min_eq_right (abs_le.mp hs).2, max_eq_right (abs_le.mp hs).1]

theorem radialBandClip_lipschitz (H : ℝ) : LipschitzWith 1 (radialBandClip H) :=
  (LipschitzWith.id.const_min H).const_max (-H)

def clippedRadialAngularMark (ε : ℝ≥0) (r : Point d) (a : ℝ × ℝ → ℝ)
    (H s : ℝ) : ℝ :=
  radialAngularMean ε r a (radialBandClip H s) - gaussianAngularMean ε r a

theorem clippedRadialAngularMark_eq {H s : ℝ} (hs : |s| ≤ H)
    (ε : ℝ≥0) (r : Point d) (a : ℝ × ℝ → ℝ) :
    clippedRadialAngularMark ε r a H s =
      radialAngularMean ε r a s - gaussianAngularMean ε r a := by
  rw [clippedRadialAngularMark, radialBandClip_eq hs]

theorem clippedRadialAngularMark_abs_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    {K : ℝ≥0} (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {H : ℝ} (hH : 0 ≤ H) (hHp : H ≤ (d : ℝ) / 2)
    (hband : H ≤ Real.sqrt ((d : ℝ) / 2)) (s : ℝ) :
    |clippedRadialAngularMark ε r a H s| ≤ 84 * K * ε / Real.sqrt d := by
  have hc := radialBandClip_mem hH s
  exact sphereAngularMean_gaussian_source_band_le hd ε r a ha hr
    (radialBandClip H s) (hc.2.trans hHp) ((abs_le.mpr hc).trans hband)

theorem clippedRadialAngularMark_lipschitz (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {H : ℝ} (hH : 0 ≤ H) (hHd : H ≤ (d : ℝ) / 4) :
    LipschitzWith (⟨42 * K * ε / d, by positivity⟩ : ℝ≥0)
      (clippedRadialAngularMark ε r a H) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change |(radialAngularMean ε r a (radialBandClip H s) - gaussianAngularMean ε r a) -
    (radialAngularMean ε r a (radialBandClip H t) - gaussianAngularMean ε r a)| ≤
      (42 * K * ε / d) * |s - t|
  rw [sub_sub_sub_cancel_right]
  have hs := (radialBandClip_mem hH s).2.trans hHd
  have ht := (radialBandClip_mem hH t).2.trans hHd
  have hc : |radialBandClip H s - radialBandClip H t| ≤ |s - t| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (radialBandClip_lipschitz H).dist_le_mul s t
  exact (radialAngularMean_source_sub_le hd ε r ha hr hs ht).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))

def clippedRadialAngularSymbol (hd : 0 < d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (K : ℝ≥0)
    (ha : LipschitzWith K a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (H : ℝ) (hH : 0 ≤ H) (hHd : H ≤ (d : ℝ) / 4)
    (hband : H ≤ Real.sqrt ((d : ℝ) / 2)) : BoundedSymbol (Point d) where
  symbol ξ := clippedRadialAngularMark ε r a H (shellX d 0 ξ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (((clippedRadialAngularMark_lipschitz hd ε r ha hr hH hHd).continuous.comp
      (continuous_shellX d 0)).measurable)
  bound := ⟨84 * K * ε / Real.sqrt d, by positivity⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact clippedRadialAngularMark_abs_le hd ε r a ha hr hH
      (hHd.trans (by
        have hn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith only [hn] : (d : ℝ) / 4 ≤ (d : ℝ) / 2)) hband _

theorem clippedRadialAngularSymbol_eq_on_band (hd : 0 < d)
    (ε : ℝ≥0) (r ξ : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (K : ℝ≥0) (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {H : ℝ} (hH : 0 ≤ H) (hHd : H ≤ (d : ℝ) / 4)
    (hband : H ≤ Real.sqrt ((d : ℝ) / 2)) (hξ : |shellX d 0 ξ| ≤ H) :
    (clippedRadialAngularSymbol hd ε r a K ha hr H hH hHd hband).symbol ξ =
      (averagedFrameAngularSymbol ε r a).symbol ξ -
        (gaussianAngularMean ε r a : ℂ) := by
  rw [averagedFrameAngularSymbol_radial hd]
  change (clippedRadialAngularMark ε r a H (shellX d 0 ξ) : ℂ) = _
  rw [clippedRadialAngularMark_eq hξ, Complex.ofReal_sub]

theorem uniform_clippedRadialAngularMark_band {H : ℝ} (_hH : 0 ≤ H) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      0 < d ∧ H ≤ (d : ℝ) / 4 ∧ H ≤ Real.sqrt ((d : ℝ) / 2) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (max (4 * H) (2 * H ^ 2))
  refine ⟨max D 1, ?_⟩
  intro d hd
  have hp : 0 < d := by omega
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 1).trans hd
  have h₁ := (le_max_left (4 * H) (2 * H ^ 2)).trans (hD.trans hDd)
  have h₂ := (le_max_right (4 * H) (2 * H ^ 2)).trans (hD.trans hDd)
  refine ⟨hp, by linarith only [h₁], ?_⟩
  have hs := Real.sq_sqrt (show 0 ≤ (d : ℝ) / 2 by positivity)
  have hn := Real.sqrt_nonneg ((d : ℝ) / 2)
  nlinarith only [h₂, hs, hn]

end HighDimensionalNeumannPolya
