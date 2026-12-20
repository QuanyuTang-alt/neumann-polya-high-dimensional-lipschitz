module

public import HighDimensionalNeumannPolya.NuclearCountable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Weak averaging against a fixed genuine trace-class operator. An actual
countable nuclear expansion proves integrability and interchange; strong
measurability of the operator-valued family is not assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem operatorTrace_mul_nuclearSeries (s : NuclearSeries ℕ H H)
    (A : H →L[ℂ] H) :
    operatorTrace (A * s.operator) =
      ∑' i, ⟪s.source i, A (s.target i)⟫_ℂ := by
  rw [show A * s.operator = (s.mapTarget A).operator from
    s.mapTarget_operator A |>.symm, NuclearSeries.operatorTrace_eq_trace]
  rfl

theorem weakOperatorAverage_trace (α : Type*) [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (A : α → H →L[ℂ] H) (M T : H →L[ℂ] H)
    (hT : IsTraceClass T)
    (hm : ∀ f g : H, Measurable (fun x => ⟪f, A x g⟫_ℂ))
    {C : ℝ} (_hC : 0 ≤ C) (hn : ∀ x, ‖A x‖ ≤ C)
    (hmean : ∀ f g : H, (∫ x, ⟪f, A x g⟫_ℂ ∂μ) = ⟪f, M g⟫_ℂ) :
    Integrable (fun x => operatorTrace (A x * T)) μ ∧
      (∫ x, operatorTrace (A x * T) ∂μ) = operatorTrace (M * T) := by
  obtain ⟨s, rfl⟩ := hT
  let F (i : ℕ) (x : α) : ℂ := ⟪s.source i, A x (s.target i)⟫_ℂ
  have hbound (i : ℕ) (x : α) :
      ‖F i x‖ ≤ C * (‖s.target i‖ * ‖s.source i‖) := by
    calc
      _ ≤ ‖s.source i‖ * ‖A x (s.target i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖s.source i‖ * (C * ‖s.target i‖) :=
        mul_le_mul_of_nonneg_left
          ((A x).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hi (i : ℕ) : Integrable (F i) μ :=
    (integrable_const (C * (‖s.target i‖ * ‖s.source i‖))).mono'
      ((hm _ _).aestronglyMeasurable) (Filter.Eventually.of_forall (hbound i))
  have hs : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (s.summable_cost.mul_left C)
    intro i
    have h := integral_mono (hi i).norm (integrable_const _) (hbound i)
    simpa only [integral_const, probReal_univ, one_smul] using h
  have ht (x : α) : ‖∑' i, F i x‖ ≤ C * s.cost := by
    rw [← operatorTrace_mul_nuclearSeries]
    rw [show A x * s.operator = (s.mapTarget (A x)).operator from
      (s.mapTarget_operator (A x)).symm, NuclearSeries.operatorTrace_eq_trace]
    exact ((s.mapTarget (A x)).norm_trace_le_cost.trans
      (s.mapTarget_cost_le (A x))).trans
        (mul_le_mul_of_nonneg_right (hn x) s.cost_nonneg)
  have hmeas : AEStronglyMeasurable (fun x => ∑' i, F i x) μ :=
    (Measurable.tsum (fun i => hm (s.source i) (s.target i))).aestronglyMeasurable
  have hit : Integrable (fun x => ∑' i, F i x) μ :=
    (integrable_const (C * s.cost)).mono' hmeas (Filter.Eventually.of_forall ht)
  simp_rw [operatorTrace_mul_nuclearSeries]
  refine ⟨hit, ?_⟩
  calc
    _ = ∑' i, ∫ x, F i x ∂μ :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' i, ⟪s.source i, M (s.target i)⟫_ℂ :=
      tsum_congr (fun i => hmean _ _)

end HighDimensionalNeumannPolya
