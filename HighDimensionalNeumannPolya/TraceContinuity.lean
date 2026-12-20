module

public import HighDimensionalNeumannPolya.TraceIntegration
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
Uniformly bounded strongly convergent left factors preserve nuclear
convergence when multiplied by a fixed trace-class operator. For right
factors the corresponding strong convergence is required of adjoints.
The proof uses the summable rank-one expansion and dominated convergence
of its costs, so it applies to arbitrary filter limits.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators
open Filter

namespace HighDimensionalNeumannPolya

variable {H K L α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

theorem traceNorm_adjoint (A : H →L[ℂ] K) : traceNorm A.adjoint = traceNorm A := by
  rw [traceNorm, traceNorm, nuclearNorm_adjoint]

omit [CompleteSpace H] in
theorem tendsto_traceNorm_comp_left_of_strong {A : H →L[ℂ] K} (hA : IsTraceClass A)
    {l : Filter α} {B : α → K →L[ℂ] L} {B₀ : K →L[ℂ] L}
    (hstrong : ∀ x, Tendsto (fun i => B i x) l (nhds (B₀ x)))
    {C : ℝ} (hbound : ∀ i, ‖B i‖ ≤ C) :
    Tendsto (fun i => traceNorm ((B i - B₀).comp A)) l (nhds 0) := by
  let s := hA.choose
  have hrep : s.operator = A := hA.choose_spec
  have hs : Summable (fun j => (C + ‖B₀‖) * (‖s.target j‖ * ‖s.source j‖)) :=
    s.summable_cost.mul_left _
  have hterm (j : ℕ) : Tendsto
      (fun i => ‖(B i - B₀) (s.target j)‖ * ‖s.source j‖) l (nhds 0) := by
    simpa only [sub_apply, sub_self, norm_zero, zero_mul] using
      ((hstrong (s.target j)).sub
        (tendsto_const_nhds (x := B₀ (s.target j)))).norm.mul_const ‖s.source j‖
  have hdom : ∀ᶠ i in l, ∀ j : ℕ,
      ‖‖(B i - B₀) (s.target j)‖ * ‖s.source j‖‖ ≤
        (C + ‖B₀‖) * (‖s.target j‖ * ‖s.source j‖) := by
    apply Eventually.of_forall
    intro i j
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (‖B i - B₀‖ * ‖s.target j‖) * ‖s.source j‖ :=
        mul_le_mul_of_nonneg_right ((B i - B₀).le_opNorm _) (norm_nonneg _)
      _ ≤ ((C + ‖B₀‖) * ‖s.target j‖) * ‖s.source j‖ := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (hbound i) le_rfl)
      _ = _ := mul_assoc _ _ _
  have ht : Tendsto (fun i => ∑' j, ‖(B i - B₀) (s.target j)‖ * ‖s.source j‖)
      l (nhds 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs hterm hdom
  have hle (i : α) :
      traceNorm ((B i - B₀).comp A) ≤
        ∑' j, ‖(B i - B₀) (s.target j)‖ * ‖s.source j‖ := by
    have h := TraceOperator.ofExpansion_norm_le (s.mapTarget (B i - B₀))
    change traceNorm (s.mapTarget (B i - B₀)).operator ≤ (s.mapTarget (B i - B₀)).cost at h
    rw [NuclearSeries.mapTarget_operator, hrep] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => ENNReal.toReal_nonneg) hle

theorem tendsto_traceNorm_comp_right_of_adjoint_strong {A : H →L[ℂ] K}
    (hA : IsTraceClass A) {l : Filter α} {B : α → L →L[ℂ] H} {B₀ : L →L[ℂ] H}
    (hstrong : ∀ x, Tendsto (fun i => (B i).adjoint x) l (nhds (B₀.adjoint x)))
    {C : ℝ} (hbound : ∀ i, ‖B i‖ ≤ C) :
    Tendsto (fun i => traceNorm (A.comp (B i - B₀))) l (nhds 0) := by
  have h := tendsto_traceNorm_comp_left_of_strong hA.adjoint hstrong
    (fun i => by simpa only [ContinuousLinearMap.adjoint.norm_map] using hbound i)
  have he (i : α) : (B i).adjoint - B₀.adjoint = (B i - B₀).adjoint :=
    (map_sub ContinuousLinearMap.adjoint _ _).symm
  simpa only [he, ← ContinuousLinearMap.adjoint_comp, traceNorm_adjoint] using h

namespace TraceOperator

omit [CompleteSpace H] in
theorem compLeft_tendsto_of_strong (A : TraceOperator H K)
    {l : Filter α} {B : α → K →L[ℂ] L} {B₀ : K →L[ℂ] L}
    (hstrong : ∀ x, Tendsto (fun i => B i x) l (nhds (B₀ x)))
    {C : ℝ} (hbound : ∀ i, ‖B i‖ ≤ C) :
    Tendsto (fun i => compLeft (B i) A) l (nhds (compLeft B₀ A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (i : α) : ‖compLeft (B i) A - compLeft B₀ A‖ =
      traceNorm ((B i - B₀).comp A.operator) := by
    rw [norm_def, operator_sub, compLeft_operator, compLeft_operator,
      ContinuousLinearMap.sub_comp]
  simp_rw [he]
  exact tendsto_traceNorm_comp_left_of_strong A.traceClass hstrong hbound

theorem compRight_tendsto_of_adjoint_strong (A : TraceOperator H K)
    {l : Filter α} {B : α → L →L[ℂ] H} {B₀ : L →L[ℂ] H}
    (hstrong : ∀ x, Tendsto (fun i => (B i).adjoint x) l (nhds (B₀.adjoint x)))
    {C : ℝ} (hbound : ∀ i, ‖B i‖ ≤ C) :
    Tendsto (fun i => compRight (B i) A) l (nhds (compRight B₀ A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (i : α) : ‖compRight (B i) A - compRight B₀ A‖ =
      traceNorm (A.operator.comp (B i - B₀)) := by
    rw [norm_def, operator_sub, compRight_operator, compRight_operator,
      ContinuousLinearMap.comp_sub]
  simp_rw [he]
  exact tendsto_traceNorm_comp_right_of_adjoint_strong A.traceClass hstrong hbound

omit [CompleteSpace H] in
theorem compLeft_tendsto_of_strong_and_trace
    {l : Filter α} {A : α → TraceOperator H K} {A₀ : TraceOperator H K}
    (hA : Tendsto A l (nhds A₀))
    {B : α → K →L[ℂ] L} {B₀ : K →L[ℂ] L}
    (hstrong : ∀ x, Tendsto (fun i => B i x) l (nhds (B₀ x)))
    {C : ℝ} (hbound : ∀ i, ‖B i‖ ≤ C) :
    Tendsto (fun i => compLeft (B i) (A i)) l (nhds (compLeft B₀ A₀)) := by
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hA).const_mul C
  have hf := tendsto_iff_norm_sub_tendsto_zero.mp (compLeft_tendsto_of_strong A₀ hstrong hbound)
  have hu : Tendsto
      (fun i => C * ‖A i - A₀‖ + ‖compLeft (B i) A₀ - compLeft B₀ A₀‖) l (nhds 0) := by
    simpa only [mul_zero, add_zero] using ht.add hf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => norm_nonneg _)
  intro i
  change ‖compLeft (B i) (A i) - compLeft B₀ A₀‖ ≤
    C * ‖A i - A₀‖ + ‖compLeft (B i) A₀ - compLeft B₀ A₀‖
  have he : compLeft (B i) (A i) - compLeft B₀ A₀ =
      compLeft (B i) (A i - A₀) + (compLeft (B i) A₀ - compLeft B₀ A₀) := by
    rw [map_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ ‖B i‖ * ‖A i - A₀‖ := traceNorm_comp_left_le (A i - A₀).traceClass (B i)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)

theorem compRight_tendsto_of_adjoint_strong_and_trace
    {l : Filter α} {A : α → TraceOperator H K} {A₀ : TraceOperator H K}
    (hA : Tendsto A l (nhds A₀))
    {B : α → L →L[ℂ] H} {B₀ : L →L[ℂ] H}
    (hstrong : ∀ x, Tendsto (fun i => (B i).adjoint x) l (nhds (B₀.adjoint x)))
    {C : ℝ} (hbound : ∀ i, ‖B i‖ ≤ C) :
    Tendsto (fun i => compRight (B i) (A i)) l (nhds (compRight B₀ A₀)) := by
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hA).const_mul C
  have hf := tendsto_iff_norm_sub_tendsto_zero.mp
    (compRight_tendsto_of_adjoint_strong A₀ hstrong hbound)
  have hu : Tendsto
      (fun i => C * ‖A i - A₀‖ + ‖compRight (B i) A₀ - compRight B₀ A₀‖) l (nhds 0) := by
    simpa only [mul_zero, add_zero] using ht.add hf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => norm_nonneg _)
  intro i
  change ‖compRight (B i) (A i) - compRight B₀ A₀‖ ≤
    C * ‖A i - A₀‖ + ‖compRight (B i) A₀ - compRight B₀ A₀‖
  have he : compRight (B i) (A i) - compRight B₀ A₀ =
      compRight (B i) (A i - A₀) + (compRight (B i) A₀ - compRight B₀ A₀) := by
    rw [map_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ ‖B i‖ * ‖A i - A₀‖ := traceNorm_comp_right_le (A i - A₀).traceClass (B i)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)

end TraceOperator

end HighDimensionalNeumannPolya
