module

public import HighDimensionalNeumannPolya.FiniteCommonSignInclusiveCountAverage
public import HighDimensionalNeumannPolya.FiniteInclusiveSpectralCount
public import HighDimensionalNeumannPolya.FiniteSpectralCountMeasurability
public import HighDimensionalNeumannPolya.FiniteCompressedDensityCover

/-!
Common-sign count perturbations on actual directional density covers.
The two counts have independent strict/inclusive conventions. All
measurability and density integrability premises are discharged.
Local real self-adjointness is supplied explicitly; it is stronger
than self-adjointness only on the closed averaging segment.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

theorem finiteMatrixNegativeCountWithInclusion_le_finrank
    (inclusive : Bool) (A : H →L[ℂ] H) :
    finiteMatrixNegativeCountWithInclusion inclusive A ≤ Module.finrank ℂ H :=
  LinearMap.finrank_le_finrank_of_injective
    (boundaryCountSubspace inclusive (-A)).subtype_injective

theorem measurable_finiteMatrixNegativeCountWithInclusion
    {P : Type*} [MeasurableSpace P] (inclusive : Bool)
    {A : P → H →L[ℂ] H} (hA : Measurable A)
    (hreal : ∀ p, IsSelfAdjoint (A p)) :
    Measurable (fun p => finiteMatrixNegativeCountWithInclusion inclusive (A p)) := by
  cases inclusive
  · exact measurable_finiteMatrixNegativeCount hA hreal
  · have he (p) : finiteMatrixNegativeCountWithInclusion true (A p) =
        Module.finrank ℂ H - finiteMatrixNegativeCount (-A p) :=
      Nat.eq_sub_of_add_eq (finiteMatrixInclusiveCount_add_opposite_strictCount (A p) (hreal p))
    simp_rw [he]
    exact measurable_const.sub
      (measurable_finiteMatrixNegativeCount hA.neg (fun p => (hreal p).neg))

theorem integrable_density_finiteMatrixCount_difference
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (qi bi : Bool)
    {A B : P → H →L[ℂ] H} (hA : Measurable A) (hB : Measurable B)
    (hrealA : ∀ p, IsSelfAdjoint (A p)) (hrealB : ∀ p, IsSelfAdjoint (B p))
    {ρ : P → ℝ} (hρ : Integrable ρ μ) :
    Integrable (fun p => ρ p *
      |(finiteMatrixNegativeCountWithInclusion qi (A p) : ℝ) -
        finiteMatrixNegativeCountWithInclusion bi (B p)|) μ := by
  have hmA := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_finiteMatrixNegativeCountWithInclusion qi hA hrealA)
  have hmB := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_finiteMatrixNegativeCountWithInclusion bi hB hrealB)
  have hm := continuous_abs.measurable.comp (hmA.sub hmB)
  apply (hρ.norm.mul_const (Module.finrank ℂ H : ℝ)).mono'
    (hρ.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable)
  filter_upwards with p
  have hq : (finiteMatrixNegativeCountWithInclusion qi (A p) : ℝ) ≤
      (Module.finrank ℂ H : ℝ) := by
    exact_mod_cast finiteMatrixNegativeCountWithInclusion_le_finrank qi (A p)
  have hb : (finiteMatrixNegativeCountWithInclusion bi (B p) : ℝ) ≤
      (Module.finrank ℂ H : ℝ) := by
    exact_mod_cast finiteMatrixNegativeCountWithInclusion_le_finrank bi (B p)
  have hq0 : (0 : ℝ) ≤ finiteMatrixNegativeCountWithInclusion qi (A p) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ finiteMatrixNegativeCountWithInclusion bi (B p) := Nat.cast_nonneg _
  have hd : |(finiteMatrixNegativeCountWithInclusion qi (A p) : ℝ) -
      finiteMatrixNegativeCountWithInclusion bi (B p)| ≤ (Module.finrank ℂ H : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa only [Function.comp_def, Pi.sub_apply, Pi.mul_apply,
    norm_mul, Real.norm_eq_abs, abs_abs] using
    mul_le_mul_of_nonneg_left hd (norm_nonneg (ρ p))

theorem exists_finiteMatrix_commonSign_directional_cover_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P Z ι H : Type*) [MeasurableSpace P] [MeasurableSpace Z] [Fintype ι]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [FiniteDimensional ℂ H],
        ∀ (μ : Measure P) (ρ : P → ℂ) (D : FiniteDirectionalDensityCover P Z ι μ ρ),
          (∀ i, Integrable (fun p => (D.pieceDensity i p).re) μ) →
          (∀ i p, D.pieceDensity i p = ((D.pieceDensity i p).re : ℂ)) →
          (∀ i p, 0 ≤ (D.pieceDensity i p).re) →
          ∀ (A : P → H →L[ℂ] H), Measurable A → (∀ p, IsSelfAdjoint (A p)) →
          ∀ (X : H →L[ℂ] H), IsSelfAdjoint X →
          ∀ (Y : TraceOperator H H), IsSelfAdjoint Y.operator →
          ∀ Λ σ : ℝ, 0 < Λ → |σ| = 1 →
          ∀ (L : ι → Z → FiniteSignedAnalyticLine H σ),
            (∀ i t (s : ℝ), (L i t).operator (s : ℂ) = A (D.coordinate i (t, s))) →
            (∀ i t s, (L i t).density s = D.pieceDensity i (D.coordinate i (t, s))) →
            (∀ i t, ∀ s ∈ Icc (L i t).left (L i t).right,
              ∀ᶠ u : ℝ in 𝓝 s, IsSelfAdjoint ((L i t).operator (u : ℂ))) →
            (∀ i, Integrable (fun t => (L i t).cost 1) (D.transverseMeasure i)) →
            ∀ qi bi : Bool,
            (∫ p, (ρ p).re *
              |(finiteMatrixNegativeCountWithInclusion qi
                  ((Λ : ℂ) • A p - X - Y.operator) : ℝ) -
                finiteMatrixNegativeCountWithInclusion bi ((Λ : ℂ) • A p - X)| ∂μ) ≤
              C * Λ⁻¹ * ‖Y‖ * ∑ i, ∫ t, (L i t).cost 1 ∂D.transverseMeasure i := by
  obtain ⟨C, hC, hline⟩ :=
    exists_finiteMatrix_commonSign_inclusive_count_perturbation_average hχ hR hcut hχtop
  refine ⟨C, hC, ?_⟩
  intro P Z ι H _ _ _ _ _ _ _ μ ρ D hint hpiece hpos A hA hreal
    X hX Y hY Λ σ hΛ hσ L hOp hden hlocal hcost qi bi
  let F : P → ℝ := fun p =>
    |(finiteMatrixNegativeCountWithInclusion qi
        ((Λ : ℂ) • A p - X - Y.operator) : ℝ) -
      finiteMatrixNegativeCountWithInclusion bi ((Λ : ℂ) • A p - X)|
  have hscaled : ∀ p, IsSelfAdjoint ((Λ : ℂ) • A p - X) := fun p =>
    ((show IsSelfAdjoint (Λ : ℂ) by simp [isSelfAdjoint_iff]).smul (hreal p)).sub hX
  have hG (i) : Integrable (fun p => (D.pieceDensity i p).re * F p) μ :=
    integrable_density_finiteMatrixCount_difference μ qi bi
      (((hA.const_smul (Λ : ℂ)).sub measurable_const).sub measurable_const)
      ((hA.const_smul (Λ : ℂ)).sub measurable_const)
      (fun p => (hscaled p).sub hY) hscaled (hint i)
  have hbound (i) : (∫ p, (D.pieceDensity i p).re * F p ∂μ) ≤
      C * Λ⁻¹ * ‖Y‖ * ∫ t, (L i t).cost 1 ∂D.transverseMeasure i := by
    let : SFinite (D.transverseMeasure i) := D.transverse_sfinite i
    have hprod : Integrable
        (fun p : Z × ℝ => (D.pieceDensity i (D.coordinate i p)).re * F (D.coordinate i p))
          ((D.transverseMeasure i).prod volume) :=
      ((D.coordinate_measurePreserving i).integrable_comp_emb
        (D.coordinate i).measurableEmbedding).mpr (hG i)
    rw [← (D.coordinate_measurePreserving i).integral_comp',
      integral_prod _ hprod, ← integral_const_mul]
    apply integral_mono_ae hprod.integral_prod_left
      ((hcost i).const_mul (C * Λ⁻¹ * ‖Y‖))
    apply Eventually.of_forall
    intro t
    have hρreal (s) : (L i t).density s = (((L i t).density s).re : ℂ) := by
      rw [hden i t s]
      exact hpiece i _
    have hρsmooth : ContDiff ℝ ∞ (fun s => ((L i t).density s).re) :=
      Complex.reCLM.contDiff.comp (L i t).density_smooth
    have hρcompact : HasCompactSupport (fun s => ((L i t).density s).re) :=
      (L i t).density_compact.comp_left (by simp : Complex.re (0 : ℂ) = 0)
    have hsupp : tsupport (fun s => ((L i t).density s).re) ⊆
        tsupport (L i t).density :=
      tsupport_comp_subset (by simp : Complex.re (0 : ℂ) = 0) _
    have he := hline H (L i t).operator X hX Y hY Λ (L i t).κ (L i t).height σ
      hΛ (L i t).κ_pos (L i t).height_pos (L i t).height_le_one hσ
      (fun s => ((L i t).density s).re) hρsmooth hρcompact
      (L i t).left (L i t).right (L i t).left_le_right
      (fun hs => (L i t).left_off_support (hsupp hs))
      (fun hs => (L i t).right_off_support (hsupp hs))
      (fun s _ => by rw [hden i t s]; exact hpos i _)
      (L i t).analytic_real (hlocal i t) (L i t).differentiable_strip
      (L i t).signed_coercivity qi bi
    have hder : scaledDensityDerivativeCost
        (fun s => (((L i t).density s).re : ℂ)) 2 (L i t).height =
        scaledDensityDerivativeCost (L i t).density 2 (L i t).height := by
      congr 1
      exact funext fun s => (hρreal s).symm
    rw [hder] at he
    simp_rw [F, ← hOp i t, ← hden i t]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (L i t).left (L i t).right) (fun s hs => by
        rw [(L i t).density_zero_off_interval s hs, Complex.zero_re, zero_mul])]
    apply he.trans_eq
    simp only [FiniteSignedAnalyticLine.cost, pow_one, mul_inv_rev]
    ring
  have hsplit : (fun p => (ρ p).re * F p) =
      fun p => ∑ i, (D.pieceDensity i p).re * F p := by
    funext p
    rw [D.density_sum p]
    change Complex.reCLM (∑ i, D.pieceDensity i p) * F p = _
    rw [map_sum, Finset.sum_mul]
    rfl
  rw [hsplit, integral_finsetSum _ (fun i _ => hG i)]
  exact (Finset.sum_le_sum fun i _ => hbound i).trans_eq
    (Finset.mul_sum _ _ _).symm

end HighDimensionalNeumannPolya
