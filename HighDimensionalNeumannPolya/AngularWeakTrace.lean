module

public import HighDimensionalNeumannPolya.AngularKernelTrace
public import HighDimensionalNeumannPolya.AveragedHilbertSchmidtTrace
public import Mathlib.MeasureTheory.Function.L2Space

/-!
Weakly measurable angular operators paired with arbitrary fixed
Hilbert--Schmidt operators. Countable genuine trace diagonals avoid a
kernel representation assumption on the complementary path.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem aestronglyMeasurable_operatorTrace_of_weak
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : α → H →L[ℂ] H)
    (hm : ∀ f g : H, Measurable (fun x => ⟪f, A x g⟫_ℂ))
    (hclass : ∀ᵐ x ∂μ, IsTraceClass (A x)) :
    AEStronglyMeasurable (fun x => operatorTrace (A x)) μ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let := orthonormal_countable b.orthonormal
  have hsum : Measurable (fun x => ∑' i, ⟪b i, A x (b i)⟫_ℂ) :=
    Measurable.tsum (fun i => hm (b i) (b i))
  apply hsum.aestronglyMeasurable.congr
  filter_upwards [hclass] with x hx
  exact (operatorTrace_eq_diagonal_tsum hx b).symm

theorem integrable_operatorTrace_hilbertSchmidt_pairing
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : α → H →L[ℂ] H)
    (hm : ∀ f g : H, Measurable (fun x => ⟪f, S x g⟫_ℂ))
    (hS : ∀ᵐ x ∂μ, IsHilbertSchmidt (S x))
    (hiS : Integrable (fun x => hilbertSchmidtNorm (S x)) μ)
    (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
    Integrable (fun x => operatorTrace (T * S x)) μ ∧
      (∫ x, ‖operatorTrace (T * S x)‖ ∂μ) ≤
        hilbertSchmidtNorm T * ∫ x, hilbertSchmidtNorm (S x) ∂μ := by
  have hclass : ∀ᵐ x ∂μ, IsTraceClass (T * S x) := by
    filter_upwards [hS] with x hx
    exact hilbertSchmidt_mul_isTraceClass hT hx
  have hmT : ∀ f g : H, Measurable (fun x => ⟪f, (T * S x) g⟫_ℂ) := by
    intro f g
    have he (x : α) : ⟪f, (T * S x) g⟫_ℂ = ⟪T.adjoint f, S x g⟫_ℂ := by
      exact (ContinuousLinearMap.adjoint_inner_left T (S x g) f).symm
    simp_rw [he]
    exact hm _ _
  have hmeas := aestronglyMeasurable_operatorTrace_of_weak μ _ hmT hclass
  have hpoint : ∀ᵐ x ∂μ,
      ‖operatorTrace (T * S x)‖ ≤ hilbertSchmidtNorm T * hilbertSchmidtNorm (S x) := by
    filter_upwards [hS] with x hx
    exact (norm_operatorTrace_le_traceNorm
      (hilbertSchmidt_mul_isTraceClass hT hx)).trans (traceNorm_hilbertSchmidt_mul_le hT hx)
  have hi := (hiS.const_mul (hilbertSchmidtNorm T)).mono' hmeas hpoint
  refine ⟨hi, ?_⟩
  have h := integral_mono_ae hi.norm (hiS.const_mul (hilbertSchmidtNorm T)) hpoint
  simpa only [integral_const_mul] using h

theorem averaged_hilbertSchmidt_trace_pairing_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : α → H →L[ℂ] H)
    (hm : ∀ f g : H, Measurable (fun x => ⟪f, S x g⟫_ℂ))
    (hS : ∀ᵐ x ∂μ, IsHilbertSchmidt (S x))
    (hiS : Integrable (fun x => hilbertSchmidtNorm (S x)) μ)
    (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T)
    {B C k d : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hnT : hilbertSchmidtNorm T ≤ C * Real.sqrt B)
    (hnS : (∫ x, hilbertSchmidtNorm (S x) ∂μ) ≤
      k * Real.sqrt B / Real.sqrt d) :
    Integrable (fun x => operatorTrace (T * S x)) μ ∧
      (∫ x, ‖operatorTrace (T * S x)‖ ∂μ) ≤ C * k * B / Real.sqrt d := by
  have h := integrable_operatorTrace_hilbertSchmidt_pairing μ S hm hS hiS T hT
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ (C * Real.sqrt B) * (k * Real.sqrt B / Real.sqrt d) :=
      mul_le_mul hnT hnS (integral_nonneg fun _ => hilbertSchmidtNorm_nonneg _)
        (mul_nonneg hC (Real.sqrt_nonneg B))
    _ = C * k * Real.sqrt B ^ 2 / Real.sqrt d := by ring
    _ = _ := by rw [Real.sq_sqrt hB]

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem measurable_frameAngularSymbol_inner (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (f g : FreeL2 d) :
    Measurable (fun U : OrthogonalFrame d =>
      ⟪f, (frameAngularSymbol ε r a U).operator volume g⟫_ℂ) := by
  let F (z : OrthogonalFrame d × Point d) : ℂ :=
    ⟪f z.2, (frameAngularValue ε r a z.1 z.2 : ℂ) * g z.2⟫_ℂ
  have hm : Measurable F :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).inner
      ((Complex.continuous_ofReal.comp
        (continuous_frameAngularValue ε r a.continuous)).measurable.mul
          ((Lp.stronglyMeasurable g).measurable.comp measurable_snd))
  have hmeas : Measurable (fun U : OrthogonalFrame d => ∫ ξ : Point d, F (U, ξ)) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have he (U : OrthogonalFrame d) :
      ⟪f, (frameAngularSymbol ε r a U).operator volume g⟫_ℂ =
        ∫ ξ : Point d, F (U, ξ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(frameAngularSymbol ε r a U).operator_coeFn volume g] with ξ hξ
    rw [hξ]
    rfl
  simp_rw [he]
  exact hmeas

theorem measurable_angularSandwich_inner (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (L A R : FreeL2 d →L[ℂ] FreeL2 d) (f g : FreeL2 d) :
    Measurable (fun U : OrthogonalFrame d =>
      ⟪f, (L * multiplierCommutator (frameAngularSymbol ε r a U) A * R) g⟫_ℂ) := by
  have h₁ := measurable_frameAngularSymbol_inner ε r a (L.adjoint f) (A (R g))
  have h₂ := measurable_frameAngularSymbol_inner ε r a ((L * A).adjoint f) (R g)
  have he (U : OrthogonalFrame d) :
      ⟪f, (L * multiplierCommutator (frameAngularSymbol ε r a U) A * R) g⟫_ℂ =
        ⟪L.adjoint f, (frameAngularSymbol ε r a U).operator volume (A (R g))⟫_ℂ -
          ⟪(L * A).adjoint f, (frameAngularSymbol ε r a U).operator volume (R g)⟫_ℂ := by
    have hop : L * multiplierCommutator (frameAngularSymbol ε r a U) A * R =
        L * (frameAngularSymbol ε r a U).operator volume * (A * R) -
          (L * A) * (frameAngularSymbol ε r a U).operator volume * R := by
      unfold multiplierCommutator
      simp only [← ContinuousLinearMap.mul_def]
      rw [mul_sub, sub_mul]
      simp only [mul_assoc]
    rw [hop]
    simp only [sub_apply, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  simp_rw [he]
  exact h₁.sub h₂

theorem aestronglyMeasurable_angularSandwich_trace (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (L A R : FreeL2 d →L[ℂ] FreeL2 d)
    (hclass : ∀ᵐ U ∂frameAverage d,
      IsTraceClass (L * multiplierCommutator (frameAngularSymbol ε r a U) A * R)) :
    AEStronglyMeasurable (fun U : OrthogonalFrame d =>
      operatorTrace (L * multiplierCommutator (frameAngularSymbol ε r a U) A * R))
        (frameAverage d) :=
  aestronglyMeasurable_operatorTrace_of_weak (frameAverage d) _
    (measurable_angularSandwich_inner ε r a L A R) hclass

end HighDimensionalNeumannPolya
