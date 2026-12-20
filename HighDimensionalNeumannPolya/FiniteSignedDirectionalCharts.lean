module

public import HighDimensionalNeumannPolya.FiniteCompressedTransverseAverage
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Actual signed analytic lines and measure-preserving directional charts.
Every chart may use its own direction and nonnegative density piece.
The cost is precisely the transverse integral of the scaled line cost.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff InnerProductSpace

namespace HighDimensionalNeumannPolya

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Regularity and signed coercivity on one actual analytic line. -/
structure FiniteSignedAnalyticLine (σ : ℝ) where
  operator : ℂ → H →L[ℂ] H
  density : ℝ → ℂ
  κ : ℝ
  height : ℝ
  left : ℝ
  right : ℝ
  κ_pos : 0 < κ
  height_pos : 0 < height
  height_le_one : height ≤ 1
  left_le_right : left ≤ right
  density_smooth : ContDiff ℝ ∞ density
  density_compact : HasCompactSupport density
  left_off_support : left ∉ tsupport density
  right_off_support : right ∉ tsupport density
  density_zero_off_interval : ∀ s, s ∉ Icc left right → density s = 0
  analytic_real : ∀ s ∈ Icc left right, AnalyticAt ℂ operator (s : ℂ)
  selfAdjoint_real : ∀ s ∈ Icc left right, IsSelfAdjoint (operator (s : ℂ))
  differentiable_strip : ∀ u ∈ Ioc (0 : ℝ) height, ∀ s ∈ Icc left right,
    DifferentiableAt ℂ operator ((s : ℂ) + Complex.I * u)
  signed_coercivity : ∀ u ∈ Ioc (0 : ℝ) height, ∀ s ∈ Icc left right, ∀ v,
    κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, operator ((s : ℂ) + Complex.I * u) v⟫_ℂ).im

variable {H}

def FiniteSignedAnalyticLine.cost {σ : ℝ} (L : FiniteSignedAnalyticLine H σ)
    (q : ℕ) : ℝ :=
  (L.κ * L.height)⁻¹ ^ q * scaledDensityDerivativeCost L.density 2 L.height

theorem FiniteSignedAnalyticLine.cost_nonneg {σ : ℝ} (L : FiniteSignedAnalyticLine H σ)
    (q : ℕ) : 0 ≤ L.cost q :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr (mul_pos L.κ_pos L.height_pos).le) _)
    (scaledDensityDerivativeCost_nonneg _ _ L.height_pos.le)

theorem integral_directional_chart_norm_le
    {P Z : Type*} [MeasurableSpace P] [MeasurableSpace Z]
    (μ : Measure P) (ν : Measure Z) [SFinite ν] (e : Z × ℝ ≃ᵐ P)
    (he : MeasurePreserving e (ν.prod volume) μ)
    {G : P → ℂ} {b : Z → ℝ}
    (hG : Integrable (fun p : Z × ℝ => G (e p)) (ν.prod volume))
    (hb : Integrable b ν)
    (hle : ∀ᵐ t ∂ν, ‖∫ s : ℝ, G (e (t, s))‖ ≤ b t) :
    ‖∫ p, G p ∂μ‖ ≤ ∫ t, b t ∂ν := by
  rw [← he.integral_comp', integral_prod _ hG]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hG.integral_prod_left.norm hb hle)

theorem integral_density_piece_norm_le
    {P ι : Type*} [MeasurableSpace P] [Fintype ι] (μ : Measure P)
    {ρ : P → ℂ} {ρpiece : ι → P → ℂ} {G : P → ℂ} {b : ι → ℝ}
    (hsplit : ∀ p, ρ p = ∑ i, ρpiece i p)
    (hint : ∀ i, Integrable (fun p => ρpiece i p * G p) μ)
    (hbound : ∀ i, ‖∫ p, ρpiece i p * G p ∂μ‖ ≤ b i) :
    ‖∫ p, ρ p * G p ∂μ‖ ≤ ∑ i, b i := by
  have hs : (fun p => ρ p * G p) = fun p => ∑ i, ρpiece i p * G p := by
    funext p
    rw [hsplit, Finset.sum_mul]
  rw [hs, integral_finsetSum _ (fun i _ => hint i)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hbound i)

theorem exists_finiteCompressedSignedTrace_directional_chart_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (P Z H K : Type*) [MeasurableSpace P] [MeasurableSpace Z]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [FiniteDimensional ℂ H] [FiniteDimensional ℂ K],
        ∀ (μ : Measure P) (ν : Measure Z) [SFinite ν] (e : Z × ℝ ≃ᵐ P),
          MeasurePreserving e (ν.prod volume) μ →
          ∀ (A : P → H →L[ℂ] H) (ρ : P → ℂ) (C : K →L[ℂ] H) (a σ : ℝ),
            0 ≤ a → |σ| = 1 → ∀ L : Z → FiniteSignedAnalyticLine H σ,
              (∀ t (s : ℝ), (L t).operator (s : ℂ) = A (e (t, s))) →
              (∀ t s, (L t).density s = ρ (e (t, s))) →
              Integrable (fun p : Z × ℝ => ρ (e p) *
                operatorTrace (signedDampedResolvent (compressedResolvent (A (e p)) C) a σ))
                  (ν.prod volume) →
              Integrable (fun t => (L t).cost 1) ν →
              ‖∫ p, ρ p *
                  operatorTrace (signedDampedResolvent (compressedResolvent (A p) C) a σ)
                    ∂μ‖ ≤ C₀ * a * hilbertSchmidtNorm C ^ 2 * ∫ t, (L t).cost 1 ∂ν := by
  obtain ⟨C₀, hC₀, hline⟩ := exists_finiteCompressedSignedTrace_line_average hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro P Z H K _ _ _ _ _ _ _ _ _ _ μ ν _ e he A ρ C a σ ha hσ L hA hρ hG hcost
  have hbound : ∀ᵐ t ∂ν, ‖∫ s : ℝ, ρ (e (t, s)) *
      operatorTrace (signedDampedResolvent (compressedResolvent (A (e (t, s))) C) a σ)‖ ≤
      C₀ * a * hilbertSchmidtNorm C ^ 2 * (L t).cost 1 := by
    apply Eventually.of_forall
    intro t
    simp_rw [← hA t, ← hρ t]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (L t).left (L t).right) (fun s hs => by
        rw [(L t).density_zero_off_interval s hs, zero_mul])]
    exact (hline H K (L t).operator C a σ (L t).κ (L t).height ha hσ (L t).κ_pos
      (L t).height_pos (L t).height_le_one (L t).density (L t).density_smooth
      (L t).density_compact (L t).left (L t).right (L t).left_le_right
      (L t).left_off_support (L t).right_off_support (L t).analytic_real
      (L t).selfAdjoint_real (L t).differentiable_strip (L t).signed_coercivity).trans_eq
        (by simp only [FiniteSignedAnalyticLine.cost, pow_one]; ring)
  exact (integral_directional_chart_norm_le μ ν e he hG
    (hcost.const_mul (C₀ * a * hilbertSchmidtNorm C ^ 2)) hbound).trans_eq
      (integral_const_mul _ _)

end HighDimensionalNeumannPolya
