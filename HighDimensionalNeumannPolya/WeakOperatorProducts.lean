module

public import HighDimensionalNeumannPolya.AngularWeakTrace

/-!
Products of weakly measurable operators on a separable Hilbert space
are weakly measurable. Countable Hilbert expansions give actual
measurability for words with any number of angular multipliers.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]
  {α : Type*} [MeasurableSpace α]

def WeaklyMeasurableOperators (A : α → H →L[ℂ] H) : Prop :=
  ∀ f g : H, Measurable (fun x => ⟪f, A x g⟫_ℂ)

theorem WeaklyMeasurableOperators.mul {A B : α → H →L[ℂ] H}
    (hA : WeaklyMeasurableOperators A) (hB : WeaklyMeasurableOperators B) :
    WeaklyMeasurableOperators (fun x => A x * B x) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let := orthonormal_countable b.orthonormal
  intro f g
  have hm : Measurable (fun x => ∑' i : ι,
      ⟪f, A x (b i)⟫_ℂ * ⟪b i, B x g⟫_ℂ) :=
    Measurable.tsum (fun i => (hA f (b i)).mul (hB (b i) g))
  have he (x : α) : (∑' i : ι,
      ⟪f, A x (b i)⟫_ℂ * ⟪b i, B x g⟫_ℂ) = ⟪f, (A x * B x) g⟫_ℂ := by
    simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply] using
        b.tsum_inner_mul_inner ((A x).adjoint f) (B x g)
  simp_rw [he] at hm
  exact hm

omit [CompleteSpace H] [SeparableSpace H] in
theorem WeaklyMeasurableOperators.const (A : H →L[ℂ] H) :
    WeaklyMeasurableOperators (fun _ : α => A) :=
  fun _ _ => measurable_const

omit [CompleteSpace H] [SeparableSpace H] in
theorem WeaklyMeasurableOperators.add {A B : α → H →L[ℂ] H}
    (hA : WeaklyMeasurableOperators A) (hB : WeaklyMeasurableOperators B) :
    WeaklyMeasurableOperators (fun x => A x + B x) := by
  intro f g
  convert (hA f g).add (hB f g) using 1
  funext x
  simp only [add_apply, inner_add_right, Pi.add_apply]

omit [CompleteSpace H] [SeparableSpace H] in
theorem WeaklyMeasurableOperators.sub {A B : α → H →L[ℂ] H}
    (hA : WeaklyMeasurableOperators A) (hB : WeaklyMeasurableOperators B) :
    WeaklyMeasurableOperators (fun x => A x - B x) := by
  intro f g
  convert (hA f g).sub (hB f g) using 1
  funext x
  simp only [sub_apply, inner_sub_right, Pi.sub_apply]

theorem WeaklyMeasurableOperators.list_prod {β : Type*}
    (A : β → α → H →L[ℂ] H) (as : List β)
    (hA : ∀ a ∈ as, WeaklyMeasurableOperators (A a)) :
    WeaklyMeasurableOperators (fun x => (as.map (fun a => A a x)).prod) := by
  induction as with
  | nil => exact WeaklyMeasurableOperators.const 1
  | cons a as ih =>
    exact (hA a (by simp)).mul (ih (fun b hb => hA b (List.mem_cons_of_mem a hb)))

theorem WeaklyMeasurableOperators.trace {A : α → H →L[ℂ] H}
    (hA : WeaklyMeasurableOperators A) (μ : Measure α)
    (hclass : ∀ᵐ x ∂μ, IsTraceClass (A x)) :
    AEStronglyMeasurable (fun x => operatorTrace (A x)) μ :=
  aestronglyMeasurable_operatorTrace_of_weak μ A hA hclass

theorem WeaklyMeasurableOperators.hilbertSchmidtSq {A : α → H →L[ℂ] H}
    (hA : WeaklyMeasurableOperators A) :
    Measurable (fun x => HighDimensionalNeumannPolya.hilbertSchmidtSq (A x)) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let := orthonormal_countable b.orthonormal
  have hn (g : H) : Measurable (fun x => ENNReal.ofReal (‖A x g‖ ^ 2)) := by
    have hm : Measurable (fun x => ∑' i : ι, ENNReal.ofReal (‖⟪b i, A x g⟫_ℂ‖ ^ 2)) :=
      Measurable.tsum (fun i => ENNReal.measurable_ofReal.comp ((hA (b i) g).norm.pow_const 2))
    simp_rw [hilbertBasis_tsum_ofReal_norm_inner_sq b] at hm
    exact hm
  simp_rw [hilbertSchmidtSq_eq_hilbertBasis_tsum _ b]
  exact Measurable.tsum (fun i => hn (b i))

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem weaklyMeasurable_frameAngularSymbol (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      (frameAngularSymbol ε r a U).operator volume) :=
  measurable_frameAngularSymbol_inner ε r a

theorem weaklyMeasurable_angularCommutator (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      multiplierCommutator (frameAngularSymbol ε r a U) A) :=
  ((weaklyMeasurable_frameAngularSymbol ε r a).mul
    (WeaklyMeasurableOperators.const A)).sub
      ((WeaklyMeasurableOperators.const A).mul (weaklyMeasurable_frameAngularSymbol ε r a))

end HighDimensionalNeumannPolya
