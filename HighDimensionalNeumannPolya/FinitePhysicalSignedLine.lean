module

public import HighDimensionalNeumannPolya.PhysicalDirectionalPolynomial
public import HighDimensionalNeumannPolya.FiniteSignedPairDirectionalCharts
public import HighDimensionalNeumannPolya.FiniteNuclearTrace

/-!
Actual finite physical matrix polynomials and their signed analytic
lines. Scalar signed multiplier bounds are lifted through an
orthonormal basis; the fixed self-adjoint numerator has zero imaginary
numerical part. Analyticity and strip differentiability are proved.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace NNReal ContDiff BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {ι H : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def finiteBasisDiagonal (b : OrthonormalBasis ι ℂ H) (m : ι → ℂ) : H →L[ℂ] H :=
  ∑ i, m i • InnerProductSpace.rankOne ℂ (b i) (b i)

omit [CompleteSpace H] in
theorem finiteBasisDiagonal_inner (b : OrthonormalBasis ι ℂ H) (m : ι → ℂ) (v : H) :
    ⟪v, finiteBasisDiagonal b m v⟫_ℂ =
      ∑ i, m i * (‖⟪b i, v⟫_ℂ‖ ^ 2 : ℝ) := by
  simp only [finiteBasisDiagonal, sum_apply, smul_apply,
    inner_sum, inner_smul_right, InnerProductSpace.rankOne_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [mul_comm, ← inner_conj_symm]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem finiteBasisDiagonal_selfAdjoint (b : OrthonormalBasis ι ℂ H) (m : ι → ℝ) :
    IsSelfAdjoint (finiteBasisDiagonal b (fun i => (m i : ℂ))) := by
  apply isSelfAdjoint_sum
  intro i _
  apply (show IsSelfAdjoint (m i : ℂ) by simp [isSelfAdjoint_iff]).smul
  change (InnerProductSpace.rankOne ℂ (b i) (b i)).adjoint = _
  exact InnerProductSpace.adjoint_rankOne _ _

omit [CompleteSpace H] in
theorem finiteBasisDiagonal_signed_lower (b : OrthonormalBasis ι ℂ H)
    (m : ι → ℂ) {σ c : ℝ} (hm : ∀ i, c ≤ σ * (m i).im) (v : H) :
    c * ‖v‖ ^ 2 ≤ σ * (⟪v, finiteBasisDiagonal b m v⟫_ℂ).im := by
  rw [finiteBasisDiagonal_inner]
  change c * ‖v‖ ^ 2 ≤ σ * Complex.imCLM
    (∑ i, m i * (‖⟪b i, v⟫_ℂ‖ ^ 2 : ℝ))
  rw [map_sum]
  change c * ‖v‖ ^ 2 ≤ σ * ∑ i, (m i * (‖⟪b i, v⟫_ℂ‖ ^ 2 : ℝ)).im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [← b.sum_sq_norm_inner_right v, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

theorem analyticAt_finiteBasisDiagonal (b : OrthonormalBasis ι ℂ H)
    (m : ι → ℂ → ℂ) {z : ℂ} (hm : ∀ i, AnalyticAt ℂ (m i) z) :
    AnalyticAt ℂ (fun z => finiteBasisDiagonal b (fun i => m i z)) z := by
  unfold finiteBasisDiagonal
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (hm i).smul analyticAt_const

variable {d : ℕ}

def finitePhysicalDirectionalOperator (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (r : Point d) (y : ι → Point d)
    (e : Point d) (A : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  finiteBasisDiagonal b (fun i => physicalDirectionalMultiplier ε t eig (p i) r (y i) e z) - A

theorem analyticAt_finitePhysicalDirectionalOperator (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (r : Point d) (y : ι → Point d)
    (e : Point d) (A : H →L[ℂ] H) (z : ℂ) :
    AnalyticAt ℂ (finitePhysicalDirectionalOperator b ε t eig p r y e A) z := by
  exact (analyticAt_finiteBasisDiagonal b _ (fun i =>
    analyticAt_directionalSquaredMultiplier _ _ _ _ z)).sub analyticAt_const

theorem finitePhysicalDirectionalOperator_selfAdjoint (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (r : Point d) (y : ι → Point d)
    (e : Point d) (he : ‖e‖ = 1) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (s : ℝ) :
    IsSelfAdjoint (finitePhysicalDirectionalOperator b ε t eig p r y e A (s : ℂ)) := by
  unfold finitePhysicalDirectionalOperator
  simp_rw [physicalDirectionalMultiplier_real ε t eig _ r _ e he s]
  exact (finiteBasisDiagonal_selfAdjoint b _).sub hA

theorem finitePhysicalDirectionalOperator_signed_lower (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (r : Point d) (y : ι → Point d)
    (e : Point d) (he : ‖e‖ = 1) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (s u σ eig₀ t₀ h : ℝ) (heig₀ : 0 ≤ eig₀) (heig : eig₀ ≤ eig) (ht₀ : 0 ≤ t₀)
    (hD : ∀ i, t₀ ≤ physicalFrozenD ε t (r + s • e) (y i))
    (hu : 0 ≤ u) (hu2 : u ^ 2 ≤ t₀ / 2) (hh : 0 ≤ h)
    (hb : ∀ i, h ≤ σ * ⟪e, y i + (r + s • e)⟫_ℝ) (v : H) :
    (2 * eig₀ * t₀ * h) * u * ‖v‖ ^ 2 ≤
      σ * (⟪v, finitePhysicalDirectionalOperator b ε t eig p r y e A
        ((s : ℂ) + Complex.I * u) v⟫_ℂ).im := by
  have hl := finiteBasisDiagonal_signed_lower b
    (fun i => physicalDirectionalMultiplier ε t eig (p i) r (y i) e
      ((s : ℂ) + Complex.I * u))
    (fun i => physicalDirectionalMultiplier_signed_lower ε t eig (p i) r (y i) e he
      s u σ eig₀ t₀ h heig₀ heig ht₀ (hD i) hu hu2 hh (hb i)) v
  simpa only [finitePhysicalDirectionalOperator, sub_apply,
    inner_sub_right, Complex.sub_im, selfAdjoint_inner_im_zero A hA v, sub_zero] using hl

def finitePhysicalSignedLine (b : OrthonormalBasis ι ℂ H)
    (ε : ℝ≥0) (t eig : ℝ) (p : ι → ℝ) (r : Point d) (y : ι → Point d)
    (e : Point d) (he : ‖e‖ = 1) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (σ eig₀ t₀ h height left right : ℝ)
    (heig₀ : 0 < eig₀) (heig : eig₀ ≤ eig) (ht₀ : 0 < t₀) (hh : 0 < h)
    (hheight : 0 < height) (hheight1 : height ≤ 1) (hheight2 : height ^ 2 ≤ t₀ / 2)
    (hlr : left ≤ right)
    (hD : ∀ s ∈ Icc left right, ∀ i, t₀ ≤ physicalFrozenD ε t (r + s • e) (y i))
    (hb : ∀ s ∈ Icc left right, ∀ i, h ≤ σ * ⟪e, y i + (r + s • e)⟫_ℝ)
    (ρ : ℝ → ℂ) (hρ : ContDiff ℝ ∞ ρ) (hcompact : HasCompactSupport ρ)
    (hleft : left ∉ tsupport ρ) (hright : right ∉ tsupport ρ)
    (hzero : ∀ s, s ∉ Icc left right → ρ s = 0) :
    FiniteSignedAnalyticLine H σ where
  operator := finitePhysicalDirectionalOperator b ε t eig p r y e A
  density := ρ
  κ := 2 * eig₀ * t₀ * h
  height := height
  left := left
  right := right
  κ_pos := by positivity
  height_pos := hheight
  height_le_one := hheight1
  left_le_right := hlr
  density_smooth := hρ
  density_compact := hcompact
  left_off_support := hleft
  right_off_support := hright
  density_zero_off_interval := hzero
  analytic_real s _ := analyticAt_finitePhysicalDirectionalOperator b ε t eig p r y e A s
  selfAdjoint_real s _ := finitePhysicalDirectionalOperator_selfAdjoint b ε t eig p r y e he A hA s
  differentiable_strip u _ s _ :=
    (analyticAt_finitePhysicalDirectionalOperator b ε t eig p r y e A _).differentiableAt
  signed_coercivity u hu s hs v :=
    finitePhysicalDirectionalOperator_signed_lower b ε t eig p r y e he A hA
      s u σ eig₀ t₀ h heig₀.le heig ht₀.le (hD s hs) hu.1.le
      ((pow_le_pow_left₀ hu.1.le hu.2 2).trans hheight2) hh.le (hb s hs) v

end HighDimensionalNeumannPolya
