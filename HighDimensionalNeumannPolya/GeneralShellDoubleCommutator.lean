module

public import HighDimensionalNeumannPolya.SupportedSquarePosition
public import HighDimensionalNeumannPolya.BoundedSymbolProducts
public import HighDimensionalNeumannPolya.DampedPositionTrace

/-!
Double momentum commutators for any actual integral operator. Their
rows are derived from the operator rows. On the enlarged retained
shell, the kernel multiplier is the physical squared displacement.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace BigOperators NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def momentumDoubleCommutator (t : ℝ) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ∑ i : Fin d, multiplierCommutator (shellMomentumSymbol t i)
    (multiplierCommutator (shellMomentumSymbol t i) A)

def momentumDoubleCommutatorRow (t : ℝ) (row : Point d → FreeL2 d)
    (ξ : Point d) : FreeL2 d :=
  ∑ i : Fin d, multiplierCommutatorRow (shellMomentumSymbol t i)
    (multiplierCommutatorRow (shellMomentumSymbol t i) row) ξ

def momentumDoubleCommutatorKernel (t : ℝ) (k : Point d → Point d → ℂ)
    (ξ η : Point d) : ℂ :=
  ∑ i : Fin d, ((shellMomentumSymbol t i).symbol ξ -
    (shellMomentumSymbol t i).symbol η) ^ 2 * k ξ η

theorem momentumDoubleCommutator_rows (t : ℝ)
    (A : FreeL2 d →L[ℂ] FreeL2 d) (row : Point d → FreeL2 d)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪row ξ, f⟫_ℂ) (f : FreeL2 d) :
    momentumDoubleCommutator t A f =ᵐ[volume]
      fun ξ => ⟪momentumDoubleCommutatorRow t row ξ, f⟫_ℂ := by
  let B := fun i : Fin d => multiplierCommutator (shellMomentumSymbol t i)
    (multiplierCommutator (shellMomentumSymbol t i) A)
  let r := fun i : Fin d => multiplierCommutatorRow (shellMomentumSymbol t i)
    (multiplierCommutatorRow (shellMomentumSymbol t i) row)
  have hi (i : Fin d) : B i f =ᵐ[volume] fun ξ => ⟪r i ξ, f⟫_ℂ :=
    multiplierCommutator_rows _ _ _ (multiplierCommutator_rows _ _ _ hrow) f
  have hall := ae_all_iff.mpr hi
  simp only [momentumDoubleCommutator, sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => B i f), hall]
    with ξ hs hi
  change (∑ i : Fin d, B i f) ξ = _
  rw [hs]
  simp_rw [hi]
  simp only [momentumDoubleCommutatorRow, r, sum_inner]

theorem momentumDoubleCommutatorRow_coeFn (t : ℝ)
    (row : Point d → FreeL2 d) (k : Point d → Point d → ℂ)
    (hk : ∀ ξ, row ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (k ξ η))
    (ξ : Point d) :
    momentumDoubleCommutatorRow t row ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (momentumDoubleCommutatorKernel t k ξ η) := by
  let r := fun i : Fin d => multiplierCommutatorRow (shellMomentumSymbol t i)
    (multiplierCommutatorRow (shellMomentumSymbol t i) row)
  have hi (i : Fin d) : r i ξ =ᵐ[volume] fun η => (starRingEnd ℂ)
      (((shellMomentumSymbol t i).symbol ξ - (shellMomentumSymbol t i).symbol η) ^ 2 *
        k ξ η) := by
    have h := multiplierCommutatorRow_coeFn (shellMomentumSymbol t i) _
      (fun ξ η => ((shellMomentumSymbol t i).symbol ξ -
        (shellMomentumSymbol t i).symbol η) * k ξ η)
      (multiplierCommutatorRow_coeFn _ _ _ hk) ξ
    simpa only [pow_two, mul_assoc] using h
  have hall := ae_all_iff.mpr hi
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => r i ξ), hall]
    with η hs hi
  change (∑ i : Fin d, r i ξ) η = _
  rw [hs]
  simp_rw [hi]
  rw [momentumDoubleCommutatorKernel, map_sum]

theorem momentumDoubleCommutatorKernel_of_pos (t : ℝ)
    (k : Point d → Point d → ℂ) (ξ η : Point d)
    (hξ : 0 < shellX d t ξ) (hη : 0 < shellX d t η) :
    momentumDoubleCommutatorKernel t k ξ η =
      (momentumLength (η - ξ) ^ 2 : ℂ) * k ξ η := by
  unfold momentumDoubleCommutatorKernel
  simp_rw [shellMomentumSymbol_of_pos t _ ξ hξ, shellMomentumSymbol_of_pos t _ η hη]
  rw [← Finset.sum_mul, sum_momentumSymbol_sub_sq]
  congr 1
  rw [momentumLength, norm_sub_rev]
  push_cast
  ring

theorem momentumDoubleCommutator_supported_kernel (β : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (k : Point d → Point d → ℂ) (ξ η : Point d) :
    l.symbol ξ * momentumDoubleCommutatorKernel
      (supportedMomentumShellTime (d := d) β t) k ξ η * u.symbol η =
        l.symbol ξ * ((momentumLength (η - ξ) ^ 2 : ℂ) * k ξ η) * u.symbol η := by
  by_cases hξ : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t ξ
  · by_cases hη : 0 ≤ frozenXSymbol β ((d : ℝ) / 2) t η
    · rw [momentumDoubleCommutatorKernel_of_pos _ k ξ η
        (frozenSupport_largerShell_pos β t ξ hξ) (frozenSupport_largerShell_pos β t η hη)]
    · rw [hu η (lt_of_not_ge hη), mul_zero, mul_zero]
  · rw [hl ξ (lt_of_not_ge hξ), zero_mul, zero_mul, zero_mul, zero_mul]

theorem multiplierCommutator_sandwich (m l u : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    l.operator volume * multiplierCommutator m A * u.operator volume =
      multiplierCommutator m (l.operator volume * A * u.operator volume) := by
  simp only [multiplierCommutator, ← ContinuousLinearMap.mul_def, mul_sub, sub_mul]
  congr 1
  · simp only [← mul_assoc]
    rw [boundedSymbol_operator_mul_comm volume l m]
  · simp only [mul_assoc]
    rw [boundedSymbol_operator_mul_comm volume m u]

theorem momentumDoubleCommutator_sandwich (t : ℝ) (l u : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    l.operator volume * momentumDoubleCommutator t A * u.operator volume =
      momentumDoubleCommutator t (l.operator volume * A * u.operator volume) := by
  simp only [momentumDoubleCommutator, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [multiplierCommutator_sandwich, multiplierCommutator_sandwich]

theorem multiplierCommutator_trace_zero (m : BoundedSymbol (Point d))
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsTraceClass A) :
    IsTraceClass (multiplierCommutator m A) ∧
      operatorTrace (multiplierCommutator m A) = 0 := by
  have hL := hA.comp_left (m.operator volume)
  have hR := hA.comp_right (m.operator volume)
  refine ⟨hL.sub hR, ?_⟩
  rw [multiplierCommutator, operatorTrace_sub hL hR,
    operatorTrace_cyclic hA (m.operator volume), sub_self]

theorem momentumDoubleCommutator_trace_zero (t : ℝ)
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsTraceClass A) :
    IsTraceClass (momentumDoubleCommutator t A) ∧
      operatorTrace (momentumDoubleCommutator t A) = 0 := by
  let B := fun i : Fin d => multiplierCommutator (shellMomentumSymbol t i)
    (multiplierCommutator (shellMomentumSymbol t i) A)
  have hi (i : Fin d) : IsTraceClass (B i) ∧ operatorTrace (B i) = 0 :=
    multiplierCommutator_trace_zero _ (multiplierCommutator_trace_zero _ hA).1
  change IsTraceClass (∑ i : Fin d, B i) ∧ operatorTrace (∑ i : Fin d, B i) = 0
  have hc (s : Finset (Fin d)) : IsTraceClass (∑ i ∈ s, B i) :=
    IsTraceClass.finset_sum s B (fun i _ => (hi i).1)
  refine ⟨hc Finset.univ, ?_⟩
  have hz (s : Finset (Fin d)) : operatorTrace (∑ i ∈ s, B i) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      simpa only [zero_smul, zero_mul] using
        operatorTrace_smul (isTraceClass_zero (H := FreeL2 d) (K := FreeL2 d)) (0 : ℂ)
    | @insert i s his ih =>
      rw [Finset.sum_insert his, operatorTrace_add (hi i).1 (hc s), (hi i).2, ih, zero_add]
  exact hz Finset.univ

end HighDimensionalNeumannPolya
