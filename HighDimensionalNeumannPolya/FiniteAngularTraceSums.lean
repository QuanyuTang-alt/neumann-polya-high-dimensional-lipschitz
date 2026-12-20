module

public import HighDimensionalNeumannPolya.FiniteRadialDisplacementTrace

/-! Finite sums of genuine integrable traces and their mean absolute bounds. -/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

variable {α β H : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem list_averaged_trace_bound (μ : Measure α) (as : List β)
    (f : β → α → H →L[ℂ] H) (C : β → ℝ) (B : ℝ)
    (hf : ∀ a ∈ as, (∀ x, IsTraceClass (f a x)) ∧
      Integrable (fun x => operatorTrace (f a x)) μ ∧
        (∫ x, ‖operatorTrace (f a x)‖ ∂μ) ≤ C a * B) :
    (∀ x, IsTraceClass (as.map (fun a => f a x)).sum) ∧
      Integrable (fun x => operatorTrace (as.map (fun a => f a x)).sum) μ ∧
      (as.map (fun a => ∫ x, ‖operatorTrace (f a x)‖ ∂μ)).sum ≤ (as.map C).sum * B ∧
      (∫ x, ‖operatorTrace (as.map (fun a => f a x)).sum‖ ∂μ) ≤ (as.map C).sum * B := by
  induction as with
  | nil =>
    simp only [List.map_nil, List.sum_nil, finiteTrace_zero, zero_mul, norm_zero, integral_zero]
    exact ⟨fun _ => isTraceClass_zero, integrable_zero _ _ _, le_rfl, le_rfl⟩
  | cons a as ih =>
    have ha := hf a List.mem_cons_self
    have ht := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    have he (x : α) : operatorTrace ((a :: as).map (fun a => f a x)).sum =
        operatorTrace (f a x) + operatorTrace (as.map (fun a => f a x)).sum := by
      simp only [List.map_cons, List.sum_cons]
      exact operatorTrace_add (ha.1 x) (ht.1 x)
    have hi : Integrable (fun x => operatorTrace ((a :: as).map (fun a => f a x)).sum) μ := by
      simp_rw [he]
      exact ha.2.1.add ht.2.1
    refine ⟨fun x => (ha.1 x).add (ht.1 x), hi, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, add_mul]
      exact add_le_add ha.2.2 ht.2.2.1
    · have hn := integral_mono hi.norm (ha.2.1.norm.add ht.2.1.norm)
        (fun x => by rw [he]; exact norm_add_le _ _)
      simp only [Pi.add_apply] at hn
      rw [integral_add ha.2.1.norm ht.2.1.norm] at hn
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact hn.trans (add_le_add ha.2.2 ht.2.2.2)

end HighDimensionalNeumannPolya
