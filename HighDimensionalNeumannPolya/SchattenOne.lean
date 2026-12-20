module

public import HighDimensionalNeumannPolya.PolarDecomposition
public import HighDimensionalNeumannPolya.GramTrace
public import HighDimensionalNeumannPolya.TraceIntegration

/-!
The nuclear norm equals the intrinsic Schatten one norm
`Tr sqrt(A† A)` on separable complex Hilbert spaces. The proof uses the
constructed polar factor and an actual finite-orthonormal trace bound,
rather than a postulated singular-value or norm identity.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators
open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
theorem orthonormal_sum_norm_inner_mul_inner_le {κ : Type*} (e : κ → H)
    (he : Orthonormal ℂ e) (x y : H) (u : Finset κ) :
    (∑ i ∈ u, ‖⟪y, e i⟫_ℂ * ⟪e i, x⟫_ℂ‖) ≤ ‖y‖ * ‖x‖ := by
  simp_rw [norm_mul, norm_inner_symm y]
  calc
    _ ≤ Real.sqrt (∑ i ∈ u, ‖⟪e i, y⟫_ℂ‖ ^ 2) *
        Real.sqrt (∑ i ∈ u, ‖⟪e i, x⟫_ℂ‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt u _ _
    _ ≤ Real.sqrt (‖y‖ ^ 2) * Real.sqrt (‖x‖ ^ 2) := by
      gcongr
      · exact he.sum_inner_products_le y
      · exact he.sum_inner_products_le x
    _ = _ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem NuclearSeries.sum_re_diagonal_le_cost (s : NuclearSeries ι H H)
    {κ : Type*} [Fintype κ] (e : κ → H) (he : Orthonormal ℂ e) :
    (∑ j, (⟪e j, s.operator (e j)⟫_ℂ).re) ≤ s.cost := by
  let F : (H →L[ℂ] H) →L[ℂ] ℂ :=
    ∑ j, (innerSL ℂ (e j)).comp (ContinuousLinearMap.apply ℂ H (e j))
  have hF (B : H →L[ℂ] H) : F B = ∑ j, ⟪e j, B (e j)⟫_ℂ := by
    simp only [F, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
  have hnorm (i : ι) :
      ‖F (InnerProductSpace.rankOne ℂ (s.target i) (s.source i))‖ ≤
        ‖s.target i‖ * ‖s.source i‖ := by
    rw [hF]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right]
    exact (norm_sum_le _ _).trans ((orthonormal_sum_norm_inner_mul_inner_le e he
      (s.target i) (s.source i) Finset.univ).trans_eq (mul_comm _ _))
  have hs := s.summable_cost.of_norm_bounded hnorm
  have hmap : F s.operator = ∑' i, F (InnerProductSpace.rankOne ℂ (s.target i) (s.source i)) :=
    F.map_tsum s.summable_operators
  calc
    _ = (F s.operator).re := by rw [hF, Complex.re_sum]
    _ ≤ ‖F s.operator‖ := Complex.re_le_norm _
    _ = ‖∑' i, F (InnerProductSpace.rankOne ℂ (s.target i) (s.source i))‖ := by rw [hmap]
    _ ≤ ∑' i, ‖F (InnerProductSpace.rankOne ℂ (s.target i) (s.source i))‖ :=
      norm_tsum_le_tsum_norm hs.norm
    _ ≤ _ := hs.norm.tsum_le_tsum hnorm s.summable_cost

theorem positiveTrace_le_nuclearNorm (A : H →L[ℂ] H) :
    positiveTrace A ≤ nuclearNorm A := by
  apply le_iInf
  intro s
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  simpa only [s.property] using
    ENNReal.ofReal_le_ofReal (s.val.sum_re_diagonal_le_cost e he)

omit [CompleteSpace H] [CompleteSpace K] in
theorem isTraceClass_iff_nuclearNorm_lt_top (A : H →L[ℂ] K) :
    IsTraceClass A ↔ nuclearNorm A < ∞ := by
  constructor
  · exact IsTraceClass.nuclearNorm_lt_top
  · intro h
    obtain ⟨s, _⟩ := iInf_lt_iff.mp h
    exact ⟨s.val, s.property⟩

theorem nuclearNorm_modulus_le (A : H →L[ℂ] K) :
    nuclearNorm (operatorModulus A) ≤ nuclearNorm A := by
  by_cases hA : IsTraceClass A
  · rw [← polarFactor_adjoint_comp A]
    calc
      _ ≤ ENNReal.ofReal ‖(polarFactor A).adjoint‖ * nuclearNorm A :=
        nuclearNorm_comp_left_le hA _
      _ ≤ 1 * nuclearNorm A := by
        gcongr
        simpa only [ContinuousLinearMap.adjoint.norm_map, ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (polarFactor_norm_le A)
      _ = _ := one_mul _
  · have hn : nuclearNorm A = ∞ := by
      exact top_le_iff.mp (not_lt.mp (fun h => hA ((isTraceClass_iff_nuclearNorm_lt_top A).mpr h)))
    rw [hn]
    exact le_top

theorem nuclearNorm_le_modulus (A : H →L[ℂ] K) :
    nuclearNorm A ≤ nuclearNorm (operatorModulus A) := by
  by_cases hA : IsTraceClass (operatorModulus A)
  · conv_lhs => rw [← polarFactor_modulus A]
    calc
      _ ≤ ENNReal.ofReal ‖polarFactor A‖ * nuclearNorm (operatorModulus A) :=
        nuclearNorm_comp_left_le hA _
      _ ≤ 1 * nuclearNorm (operatorModulus A) := by
        gcongr
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (polarFactor_norm_le A)
      _ = _ := one_mul _
  · have hn : nuclearNorm (operatorModulus A) = ∞ := by
      exact top_le_iff.mp (not_lt.mp (fun h =>
        hA ((isTraceClass_iff_nuclearNorm_lt_top _).mpr h)))
    rw [hn]
    exact le_top

theorem nuclearNorm_modulus (A : H →L[ℂ] K) :
    nuclearNorm (operatorModulus A) = nuclearNorm A :=
  le_antisymm (nuclearNorm_modulus_le A) (nuclearNorm_le_modulus A)

theorem nonnegative_nuclearNorm_eq_positiveTrace_all {A : H →L[ℂ] H}
    (hA : 0 ≤ A) [SeparableSpace H] :
    nuclearNorm A = positiveTrace A := by
  by_cases ht : positiveTrace A < ∞
  · exact nonnegative_nuclearNorm_eq_positiveTrace hA ht
  · have hn : nuclearNorm A = ∞ := top_le_iff.mp (not_lt.mp
      (fun h => ht ((positiveTrace_le_nuclearNorm A).trans_lt h)))
    exact hn.trans (top_le_iff.mp (not_lt.mp ht)).symm

def schattenOneNorm (A : H →L[ℂ] K) : ℝ≥0∞ := positiveTrace (operatorModulus A)

theorem nuclearNorm_eq_schattenOneNorm (A : H →L[ℂ] K) [SeparableSpace H] :
    nuclearNorm A = schattenOneNorm A := by
  rw [← nuclearNorm_modulus A, schattenOneNorm]
  exact nonnegative_nuclearNorm_eq_positiveTrace_all (operatorModulus_nonneg A)

theorem isTraceClass_iff_schattenOneNorm_lt_top (A : H →L[ℂ] K) [SeparableSpace H] :
    IsTraceClass A ↔ schattenOneNorm A < ∞ := by
  rw [isTraceClass_iff_nuclearNorm_lt_top, nuclearNorm_eq_schattenOneNorm]

theorem TraceOperator.norm_eq_schattenOneNorm (A : TraceOperator H K) [SeparableSpace H] :
    ‖A‖ = (schattenOneNorm A.operator).toReal := by
  rw [TraceOperator.norm_def, traceNorm, nuclearNorm_eq_schattenOneNorm]

end HighDimensionalNeumannPolya
