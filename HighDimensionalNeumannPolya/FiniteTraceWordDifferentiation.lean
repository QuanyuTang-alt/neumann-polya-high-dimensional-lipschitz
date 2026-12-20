module

public import HighDimensionalNeumannPolya.TraceDifferentiation

/-!
Finite noncommutative word differentiation. The trace-class product
is differentiated in the nuclear norm; its derivative retains one
insertion at every position in the literal word.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {β H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def operatorWord (A : β → H →L[ℂ] H) (as : List β) : H →L[ℂ] H :=
  (as.map A).prod

def operatorWordVariation (A D : β → H →L[ℂ] H) : List β → H →L[ℂ] H
  | [] => 0
  | a :: as => D a * operatorWord A as + A a * operatorWordVariation A D as

theorem hasDerivAt_operatorWord (A : β → ℝ → H →L[ℂ] H) (D : β → H →L[ℂ] H)
    (as : List β) (t : ℝ) (hA : ∀ a ∈ as, HasDerivAt (A a) (D a) t) :
    HasDerivAt (fun s => operatorWord (fun a => A a s) as)
      (operatorWordVariation (fun a => A a t) D as) t := by
  induction as with
  | nil => exact hasDerivAt_const t 1
  | cons a as ih =>
    have ha := hA a List.mem_cons_self
    have ht := ih (fun b hb => hA b (List.mem_cons_of_mem a hb))
    exact ha.mul ht

theorem traceWord_isTraceClass (A : β → TraceOperator H H) (as : List β) (hne : as ≠ []) :
    IsTraceClass (operatorWord (fun a => (A a).operator) as) := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    exact (A a).traceClass.comp_right (operatorWord (fun b => (A b).operator) as)

def traceWord (A : β → TraceOperator H H) (as : List β) (hne : as ≠ []) :
    TraceOperator H H :=
  ⟨operatorWord (fun a => (A a).operator) as, traceWord_isTraceClass A as hne⟩

@[simp] theorem traceWord_operator (A : β → TraceOperator H H) (as : List β) (hne : as ≠ []) :
    (traceWord A as hne).operator = operatorWord (fun a => (A a).operator) as := rfl

theorem hasDerivAt_traceWord (A : β → ℝ → TraceOperator H H) (D : β → TraceOperator H H)
    (as : List β) (hne : as ≠ []) (t : ℝ) (hA : ∀ a ∈ as, HasDerivAt (A a) (D a) t) :
    ∃ W : TraceOperator H H,
      W.operator = operatorWordVariation (fun a => (A a t).operator) (fun a => (D a).operator) as ∧
      HasDerivAt (fun s => traceWord (fun a => A a s) as hne) W t := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    have ha := hA a List.mem_cons_self
    have htail : ∀ b ∈ as, HasDerivAt (fun s => (A b s).operator) (D b).operator t := by
      intro b hb
      exact ((TraceOperator.inclusion (H := H) (K := H)).restrictScalars ℝ).hasFDerivAt
        |>.comp_hasDerivAt t (hA b (List.mem_cons_of_mem a hb))
    have ht := hasDerivAt_operatorWord (fun b s => (A b s).operator)
      (fun b => (D b).operator) as t htail
    let W := TraceOperator.compRight (operatorWord (fun b => (A b t).operator) as) (D a) +
      TraceOperator.compRight
        (operatorWordVariation (fun b => (A b t).operator) (fun b => (D b).operator) as) (A a t)
    refine ⟨W, rfl, ?_⟩
    have h := TraceOperator.hasDerivAt_compRight ht ha
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => by
      apply TraceOperator.ext
      rfl

theorem hasDerivAt_traceWord_trace (A : β → ℝ → TraceOperator H H)
    (D : β → TraceOperator H H) (as : List β) (hne : as ≠ []) (t : ℝ)
    (hA : ∀ a ∈ as, HasDerivAt (A a) (D a) t) :
    HasDerivAt (fun s => operatorTrace (operatorWord (fun a => (A a s).operator) as))
      (operatorTrace
        (operatorWordVariation (fun a => (A a t).operator) (fun a => (D a).operator) as)) t := by
  obtain ⟨W, hW, hw⟩ := hasDerivAt_traceWord A D as hne t hA
  simpa only [traceWord_operator, hW] using TraceOperator.hasDerivAt_trace hw

end HighDimensionalNeumannPolya
