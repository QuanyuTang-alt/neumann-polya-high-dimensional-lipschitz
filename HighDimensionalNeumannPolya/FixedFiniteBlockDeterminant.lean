module

public import HighDimensionalNeumannPolya.LocalFiniteNuclearBlock
public import HighDimensionalNeumannPolya.FiniteRankDeterminant

/-!
The finite nuclear spectral block has an actual analytic determinant
in any fixed basis. Its zeros are exactly failures of invertibility
of the compressed operator. The determinant is independent of
the chosen basis.
-/

@[expose] public noncomputable section

open Module

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteBasisMatrix (b : Basis ι ℂ H) (A : H →L[ℂ] H) : Matrix ι ι ℂ :=
  LinearMap.toMatrix b b A.toLinearMap

omit [FiniteDimensional ℂ H] in
theorem finiteBasisMatrix_apply (b : Basis ι ℂ H) (A : H →L[ℂ] H) (i j : ι) :
    finiteBasisMatrix b A i j = b.repr (A (b j)) i :=
  LinearMap.toMatrix_apply b b A.toLinearMap i j

theorem finiteBasisMatrix_det_ne_zero_iff (b : Basis ι ℂ H) (A : H →L[ℂ] H) :
    (finiteBasisMatrix b A).det ≠ 0 ↔ IsUnit A := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, finiteBasisMatrix,
    LinearMap.isUnit_toMatrix_iff, ← ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]

omit [FiniteDimensional ℂ H] in
theorem finiteBasisMatrix_det_eq (b c : Basis ι ℂ H) (A : H →L[ℂ] H) :
    (finiteBasisMatrix b A).det = (finiteBasisMatrix c A).det := by
  simp only [finiteBasisMatrix, LinearMap.det_toMatrix]

omit [FiniteDimensional ℂ H] in
theorem analyticAt_finiteBasisMatrix_det (b : Basis ι ℂ H)
    {A : ℂ → H →L[ℂ] H} {z : ℂ} (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun w => (finiteBasisMatrix b (A w)).det) z := by
  have he (i j : ι) : AnalyticAt ℂ (fun w => finiteBasisMatrix b (A w) i j) z := by
    let e : (H →L[ℂ] H) →L[ℂ] ℂ :=
      ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap).comp
        (ContinuousLinearMap.apply ℂ H (b j))
    have hh := (e.analyticAt (A z)).comp (f := A) hA
    simpa only [Function.comp_def, e, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, Basis.equivFunL_apply, Basis.equivFun_apply,
      finiteBasisMatrix_apply] using hh
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ (fun i _ => he (σ i) i)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def fixedFiniteBlockDeterminant (A : ℂ → TraceOperator K K) (P : ℂ → K →L[ℂ] K)
    (z : ℂ) [FiniteDimensional ℂ (P z).range]
    (b : Basis ι ℂ (P z).range) (Λ : ℝ) (w : ℂ) : ℂ :=
  (finiteBasisMatrix b (1 - (Λ⁻¹ : ℂ) • (fixedNuclearBlock A P z w).operator)).det

theorem fixedFiniteBlockDeterminant_ne_zero_iff
    (A : ℂ → TraceOperator K K) (P : ℂ → K →L[ℂ] K)
    (z : ℂ) [FiniteDimensional ℂ (P z).range]
    (b : Basis ι ℂ (P z).range) (Λ : ℝ) (w : ℂ) :
    fixedFiniteBlockDeterminant A P z b Λ w ≠ 0 ↔
      IsUnit (1 - (Λ⁻¹ : ℂ) • (fixedNuclearBlock A P z w).operator) :=
  finiteBasisMatrix_det_ne_zero_iff b _

theorem fixedFiniteBlockDeterminant_ne_zero
    (A : ℂ → TraceOperator K K) (P : ℂ → K →L[ℂ] K)
    (z w : ℂ) [FiniteDimensional ℂ (P z).range]
    (b : Basis ι ℂ (P z).range)
    (hP : P z * P z = P z) (hQ : P w * P w = P w)
    (hc : (A w).operator * P w = P w * (A w).operator)
    (hu : IsUnit (projectionTransport (P z) (P w))) (Λ : ℝ)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (A w).operator))) :
    fixedFiniteBlockDeterminant A P z b Λ w ≠ 0 := by
  apply (fixedFiniteBlockDeterminant_ne_zero_iff A P z b Λ w).mpr
  simpa only [Complex.ofReal_one, one_smul] using
    fixedNuclearBlock_log_segment A P z w hP hQ hc hu Λ hA 1 ⟨by norm_num, le_rfl⟩

theorem analyticAt_fixedFiniteBlockDeterminant {A : ℂ → TraceOperator K K}
    {P : ℂ → K →L[ℂ] K} {z : ℂ} [FiniteDimensional ℂ (P z).range]
    (hA : AnalyticAt ℂ A z) (hP : AnalyticAt ℂ P z) (hP₀ : P z * P z = P z)
    (b : Basis ι ℂ (P z).range) (Λ : ℝ) :
    AnalyticAt ℂ (fixedFiniteBlockDeterminant A P z b Λ) z := by
  have hB := analyticAt_fixedNuclearBlock hA hP hP₀
  have hop := ((TraceOperator.inclusion (H := (P z).range) (K := (P z).range)).analyticAt
    (fixedNuclearBlock A P z z)).comp (f := fixedNuclearBlock A P z) hB
  exact analyticAt_finiteBasisMatrix_det b
    (analyticAt_const.sub (hop.const_smul (c := (Λ⁻¹ : ℂ))))

end HighDimensionalNeumannPolya
