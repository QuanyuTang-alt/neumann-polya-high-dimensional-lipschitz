module

public import HighDimensionalNeumannPolya.RealCommutatorHeat
public import HighDimensionalNeumannPolya.SupportedRootDerivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Translation differences controlled by the actual directional derivative.
The line segment is integrated against a probability measure; nonnegative
Tonelli and translation invariance then remove the intermediate points.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem square_integral_le_integral_square {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : Integrable g μ) (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let A := ∫ x, g x ∂μ
  have h := integral_nonneg (μ := μ) (f := fun x => (g x - A) ^ 2)
    (fun x => sq_nonneg _)
  have he : (fun x => (g x - A) ^ 2) =
      (fun x => g x ^ 2 - 2 * A * g x + A ^ 2) := by
    funext x
    ring
  rw [he] at h
  have hsum := integral_add (hg₂.sub (hg.const_mul (2 * A)))
    (integrable_const (A ^ 2) : Integrable (fun _ : α => A ^ 2) μ)
  have hsub := integral_sub hg₂ (hg.const_mul (2 * A))
  simp only [Pi.sub_apply] at hsum hsub
  rw [hsum, hsub, integral_const_mul, integral_const] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  change A ^ 2 ≤ _
  change 0 ≤ (∫ x, g x ^ 2 ∂μ) - 2 * A * A + A ^ 2 at h
  nlinarith only [h]

def segmentProbability : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

instance segmentProbability_isProbability : IsProbabilityMeasure segmentProbability := by
  constructor
  simp [segmentProbability, Real.volume_Icc]

theorem integral_segmentProbability_eq (g : ℝ → ℝ) :
    (∫ s, g s ∂segmentProbability) = ∫ s in (0 : ℝ)..1, g s := by
  rw [segmentProbability, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

theorem segment_difference_sq_le {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (y v : Point d) :
    (f y - f (y + v)) ^ 2 ≤
      ∫ s, (fderiv ℝ f (y + s • v) v) ^ 2 ∂segmentProbability := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hc : Continuous (fun s : ℝ => fderiv ℝ f (y + s • v) v) :=
    (hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hder (s : ℝ) : HasDerivAt (fun s : ℝ => f (y + s • v))
      (fderiv ℝ f (y + s • v) v) s :=
    (hf.differentiable (by norm_num) (y + s • v)).hasFDerivAt.comp_hasDerivAt s
      (by simpa only [id_eq, one_smul] using
        (((hasDerivAt_id s).smul_const v).const_add y))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hder s) (hc.intervalIntegrable (0 : ℝ) 1)
  simp only [zero_smul, add_zero, one_smul] at hFTC
  have hi : Integrable (fun s : ℝ => fderiv ℝ f (y + s • v) v) segmentProbability :=
    hc.integrableOn_Icc
  have hi₂ : Integrable (fun s : ℝ => (fderiv ℝ f (y + s • v) v) ^ 2)
      segmentProbability :=
    (hc.pow 2).integrableOn_Icc
  have h := square_integral_le_integral_square hi hi₂
  rw [integral_segmentProbability_eq, hFTC] at h
  have heq : (f y - f (y + v)) ^ 2 = (f (y + v) - f y) ^ 2 := by ring
  rw [heq]
  exact h

theorem lintegral_direction_translation_le {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (v : Point d) :
    (∫⁻ y : Point d, ENNReal.ofReal ((f y - f (y + v)) ^ 2)) ≤
      ∫⁻ y : Point d, ENNReal.ofReal ((fderiv ℝ f y v) ^ 2) := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hpoint (y : Point d) : ENNReal.ofReal ((f y - f (y + v)) ^ 2) ≤
      ∫⁻ s, ENNReal.ofReal ((fderiv ℝ f (y + s • v) v) ^ 2) ∂segmentProbability := by
    have hc : Continuous (fun s : ℝ => (fderiv ℝ f (y + s • v) v) ^ 2) :=
      (((hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun s : ℝ => (fderiv ℝ f (y + s • v) v) ^ 2)
        segmentProbability from hc.integrableOn_Icc)
      (Filter.Eventually.of_forall fun s => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (segment_difference_sq_le hf y v)
  have hswap :
      (∫⁻ y : Point d, ∫⁻ s,
        ENNReal.ofReal ((fderiv ℝ f (y + s • v) v) ^ 2) ∂segmentProbability) =
      ∫⁻ s, (∫⁻ y : Point d,
        ENNReal.ofReal ((fderiv ℝ f (y + s • v) v) ^ 2)) ∂segmentProbability := by
    apply lintegral_lintegral_swap
    have hc : Continuous (fun z : Point d × ℝ => (fderiv ℝ f (z.1 + z.2 • v) v) ^ 2) :=
      (((hD.comp (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply
        continuous_const).pow 2)
    exact (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
  calc
    _ ≤ ∫⁻ y : Point d, ∫⁻ s,
        ENNReal.ofReal ((fderiv ℝ f (y + s • v) v) ^ 2) ∂segmentProbability :=
      lintegral_mono hpoint
    _ = ∫⁻ s, (∫⁻ y : Point d,
        ENNReal.ofReal ((fderiv ℝ f (y + s • v) v) ^ 2)) ∂segmentProbability := hswap
    _ = ∫⁻ y : Point d, ENNReal.ofReal ((fderiv ℝ f y v) ^ 2) := by
      have htrans (s : ℝ) :
          (∫⁻ y : Point d, ENNReal.ofReal ((fderiv ℝ f (y + s • v) v) ^ 2)) =
            ∫⁻ y : Point d, ENNReal.ofReal ((fderiv ℝ f y v) ^ 2) :=
        lintegral_add_right_eq_self (fun y : Point d =>
          ENNReal.ofReal ((fderiv ℝ f y v) ^ 2)) (s • v)
      simp_rw [htrans]
      simp

theorem integral_direction_translation_le {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hi : Integrable (fun y => f y ^ 2))
    (v : Point d) (hD : Integrable (fun y => (fderiv ℝ f y v) ^ 2)) :
    (∫ y : Point d, (f y - f (y + v)) ^ 2) ≤
      ∫ y : Point d, (fderiv ℝ f y v) ^ 2 := by
  have h := lintegral_direction_translation_le hf v
  have hidiff : Integrable (fun y => (f y - f (y + v)) ^ 2) :=
    integrable_realSymbolDifference hf.continuous hi v
  rw [← ofReal_integral_eq_lintegral_ofReal
    hidiff
    (Filter.Eventually.of_forall fun y => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hD
      (Filter.Eventually.of_forall fun y => sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y => sq_nonneg _)).mp h

def physicalRealSymbol (f : Point d → ℝ) (ξ : Point d) : ℝ :=
  f (physicalMomentum ξ)

theorem contDiff_physicalRealSymbol {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (physicalRealSymbol f) := by
  apply hf.comp
  let L : Point d →L[ℝ] Point d := (2 * Real.pi) • ContinuousLinearMap.id ℝ (Point d)
  change ContDiff ℝ 1 (fun ξ => L ξ)
  exact L.contDiff

theorem fderiv_physicalRealSymbol_apply {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (ξ v : Point d) :
    fderiv ℝ (physicalRealSymbol f) ξ v =
      fderiv ℝ f (physicalMomentum ξ) (physicalMomentum v) := by
  let L : Point d →L[ℝ] Point d := (2 * Real.pi) • ContinuousLinearMap.id ℝ (Point d)
  have he : (fun ξ => L ξ) = physicalMomentum (d := d) := by
    funext ξ
    rfl
  have hL : HasFDerivAt (physicalMomentum (d := d)) L ξ := by
    rw [← he]
    exact L.hasFDerivAt
  have h := (hf.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt.comp ξ hL
  change HasFDerivAt (physicalRealSymbol f) _ ξ at h
  rw [h.fderiv]
  rfl

theorem physicalRealSymbolDifferenceIntegral_le {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hi : Integrable (fun ξ => physicalRealSymbol f ξ ^ 2))
    (v e : Point d) (hv : physicalMomentum v = momentumLength v • e)
    (hD : Integrable (fun ξ => (fderiv ℝ f (physicalMomentum ξ) e) ^ 2)) :
    realSymbolDifferenceIntegral (physicalRealSymbol f) v ≤
      momentumLength v ^ 2 *
        ((∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
          weyl d 1 ((d : ℝ) / 2)) := by
  have heq (ξ : Point d) :
      (fderiv ℝ (physicalRealSymbol f) ξ v) ^ 2 =
        momentumLength v ^ 2 * (fderiv ℝ f (physicalMomentum ξ) e) ^ 2 := by
    rw [fderiv_physicalRealSymbol_apply hf, hv, map_smul, smul_eq_mul, mul_pow]
  have hiD : Integrable (fun ξ => (fderiv ℝ (physicalRealSymbol f) ξ v) ^ 2) := by
    simp_rw [heq]
    exact hD.const_mul _
  have h := integral_direction_translation_le (contDiff_physicalRealSymbol hf) hi v hiD
  simp_rw [heq] at h
  rw [integral_const_mul] at h
  unfold realSymbolDifferenceIntegral realSymbolDifference
  exact (div_le_div_of_nonneg_right h (by
    unfold weyl
    exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one)
      (Real.rpow_nonneg (by positivity) _))).trans_eq (by ring)

theorem physicalRealSymbolCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 0 < d) {f : Point d → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable (fun ξ => physicalRealSymbol f ξ ^ 2))
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (physicalRealSymbol f ξ : ℂ))
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsize : (∫ ξ : Point d, physicalRealSymbol f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤ C₀)
    (hdir : ∀ e : Point d, ‖e‖ = 1 →
      Integrable (fun ξ => (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) ∧
        (∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
          weyl d 1 ((d : ℝ) / 2) ≤ C₁) :
    hilbertSchmidtSq (positionCommutator Ω m) ≤ ENNReal.ofReal
      ((6 * C₁ + 4 * C₀ / tailHeatDeficit 1) * domainVolume (Ω : Set (Point d)) *
        weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  apply realPositionCommutator_hilbertSchmidtSq_heat_le Ω hfinite hpos hd
    (contDiff_physicalRealSymbol hf).continuous hi m hm hC₁ (mul_nonneg (by norm_num) hC₀)
  · intro v _
    obtain ⟨e, he, hv⟩ := exists_physicalDisplacementDirection hd v
    exact ((physicalRealSymbolDifferenceIntegral_le hf hi v e hv (hdir e he).1).trans
      (mul_le_mul_of_nonneg_left (hdir e he).2 (sq_nonneg _))).trans_eq (by ring)
  · intro v
    exact (realSymbolDifferenceIntegral_size_le hd (contDiff_physicalRealSymbol hf).continuous
      hi v).trans (mul_le_mul_of_nonneg_left hsize (by norm_num))

end HighDimensionalNeumannPolya
