module

public import HighDimensionalNeumannPolya.CircleResolventEigenvectors
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
A regular positive threshold admits a spectral circle excluding zero
and enclosing exactly the real spectrum above that threshold.
No discreteness or finite-dimensional assumption is used here.
-/

@[expose] public noncomputable section

open Set Metric

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem realSpectrum_abs_le_norm (A : H →L[ℂ] H) {μ : ℝ}
    (hμ : (μ : ℂ) ∈ spectrum ℂ A) : |μ| ≤ ‖A‖ := by
  calc
    |μ| = ‖(μ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖A‖ * ‖(1 : H →L[ℂ] H)‖ := spectrum.norm_le_norm_mul_of_mem hμ
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)) (norm_nonneg A)
    _ = ‖A‖ := mul_one _

theorem exists_realThresholdSpectralCircle (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {Λ : ℝ} (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ A) :
    ∃ (c : ℂ) (R : ℝ), 0 < R ∧
      (0 : ℂ) ∉ closedBall c R ∧
      (∀ z ∈ sphere c R, z ∈ resolventSet ℂ A) ∧
      (∀ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ A →
        ((μ : ℂ) ∈ ball c R ↔ Λ < μ)) := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp
    (spectrum.isOpen_resolventSet A) (Λ : ℂ) (spectrum.notMem_iff.mp hreg)
  let δ := min η Λ / 2
  have hδ : 0 < δ := by dsimp only [δ]; exact div_pos (lt_min hη hΛ) (by norm_num)
  have hδη : δ < η := by
    have h := min_le_left η Λ
    dsimp only [δ]
    linarith only [h, hη]
  have hδΛ : δ < Λ := by
    have h := min_le_right η Λ
    dsimp only [δ]
    linarith only [h, hΛ]
  have hgap (μ : ℝ) (hμ : (μ : ℂ) ∈ spectrum ℂ A) : δ < |μ - Λ| := by
    by_contra h
    have hdist : dist (μ : ℂ) (Λ : ℂ) < η := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (le_of_not_gt h).trans_lt hδη
    exact (spectrum.mem_iff.mp hμ) (hball (mem_ball.mpr hdist))
  have hdist (μ : ℝ) (hμ : (μ : ℂ) ∈ spectrum ℂ A) :
      dist (μ : ℂ) ((‖A‖ + Λ : ℝ) : ℂ) = ‖A‖ + Λ - μ := by
    have hm : μ ≤ ‖A‖ := (le_abs_self μ).trans (realSpectrum_abs_le_norm A hμ)
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith only [hm, hΛ])]
    ring
  refine ⟨((‖A‖ + Λ : ℝ) : ℂ), ‖A‖ + δ, add_pos_of_nonneg_of_pos (norm_nonneg A) hδ,
    ?_, ?_, ?_⟩
  · intro hz
    have hn := mem_closedBall.mp hz
    have hd : dist (0 : ℂ) ((‖A‖ + Λ : ℝ) : ℂ) = ‖A‖ + Λ := by
      rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [hd] at hn
    linarith only [hn, hδΛ]
  · intro z hz
    apply spectrum.notMem_iff.mp
    intro hspec
    have hre : z = (z.re : ℂ) :=
      IsSelfAdjoint.mem_spectrum_eq_re (A := H →L[ℂ] H) hA hspec
    have hs : (z.re : ℂ) ∈ spectrum ℂ A := hre ▸ hspec
    have hd := mem_sphere.mp hz
    rw [hre, hdist z.re hs] at hd
    have hμ : z.re - Λ = -δ := by linarith only [hd]
    have hg := hgap z.re hs
    rw [hμ, abs_neg, abs_of_pos hδ] at hg
    exact (lt_irrefl δ) hg
  · intro μ hμ
    rw [mem_ball, hdist μ hμ]
    constructor
    · intro hi
      by_contra hn
      have hle := le_of_not_gt hn
      have hg := hgap μ hμ
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hg
      linarith only [hi, hg]
    · intro hi
      linarith only [hi, hδ]

end HighDimensionalNeumannPolya
