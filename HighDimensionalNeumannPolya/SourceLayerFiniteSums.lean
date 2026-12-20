module

public import HighDimensionalNeumannPolya.SourceLayerSelection
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
Exact reconstruction from actual smooth source layers, and summation
of exponentially bounded Hilbert--Schmidt layer defects. The latter
has a constant independent of the finite layer cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def boundedSymbolFinsetSum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ms : ι → BoundedSymbol α) : BoundedSymbol α where
  symbol x := ∑ i ∈ s, (ms i).symbol x
  measurable := Finset.measurable_sum s (fun i _ => (ms i).measurable)
  bound := ∑ i ∈ s, (ms i).bound
  norm_le x := (norm_sum_le _ _).trans (by
    simpa only [NNReal.coe_sum] using
      (Finset.sum_le_sum (fun i _ => (ms i).norm_le x)))

theorem boundedSymbolFinsetSum_operator {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (ms : ι → BoundedSymbol α) :
    (boundedSymbolFinsetSum s ms).operator μ = ∑ i ∈ s, (ms i).operator μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply norm_le_zero_iff.mp
    simpa only [boundedSymbolFinsetSum, Finset.sum_empty, NNReal.coe_zero] using
      ((boundedSymbolFinsetSum ∅ ms).norm_operator_le μ)
  | @insert i s hi ih =>
    calc
      _ = (boundedSymbolAdd (ms i) (boundedSymbolFinsetSum s ms)).operator μ := by
        apply BoundedSymbol.operator_eq_of_symbol_eq
        intro x
        change (∑ j ∈ insert i s, (ms j).symbol x) =
          (ms i).symbol x + ∑ j ∈ s, (ms j).symbol x
        exact Finset.sum_insert hi
      _ = _ := by rw [boundedSymbolAdd_operator, ih, Finset.sum_insert hi]

theorem SupportedComplexSourceFactor.exists_finite_layer_operator_sum
    {ε : ℝ≥0} {t : ℝ} {d : ℕ} (a : SupportedComplexSourceFactor ε t d) :
    ∃ K : ℕ,
      (∑ n ∈ Finset.range (K + 1), (a.layer n).symbol.operator volume) =
        a.symbol.operator volume := by
  obtain ⟨K, hK⟩ := a.source.exists_finite_layer_decomposition
  refine ⟨K, ?_⟩
  rw [← boundedSymbolFinsetSum_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  exact hK ξ

theorem hilbertSchmidt_finset_sum {H K ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (s : Finset ι) (A : ι → H →L[ℂ] K)
    (hc : ∀ i ∈ s, IsHilbertSchmidt (A i)) :
    IsHilbertSchmidt (∑ i ∈ s, A i) ∧
      hilbertSchmidtNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hilbertSchmidtNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isHilbertSchmidt_zero, by
      simp only [hilbertSchmidtNorm, hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero,
        le_refl]⟩
  | @insert i s hi ih =>
    have ht := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    have hh := hc i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hh.add ht.1, (hilbertSchmidtNorm_add_le hh ht.1).trans
      (add_le_add le_rfl ht.2)⟩

theorem hilbertSchmidt_layer_cube_sum_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c Q B : ℝ} (hc : 0 < c) (hQ : 0 ≤ Q) (_hB : 0 ≤ B)
    (k K j : ℕ) (A : (Fin k → Fin (K + 1)) → H →L[ℂ] H)
    (hA : ∀ ns, IsHilbertSchmidt (A ns) ∧
      hilbertSchmidtNorm (A ns) ≤
        Q * Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) * Real.sqrt B) :
    IsHilbertSchmidt (∑ ns, A ns) ∧
      hilbertSchmidtNorm (∑ ns, A ns) ≤
        Q * (1 - Real.exp (-(c / ((k : ℝ) + 1))))⁻¹ ^ k *
          Real.exp (-c * (j : ℝ)) * Real.sqrt B := by
  have hsum := hilbertSchmidt_finset_sum Finset.univ A (fun ns _ => (hA ns).1)
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  apply (Finset.sum_le_sum (fun ns _ => (hA ns).2)).trans
  have hs := finite_layer_cube_exp_sum_le hc k K j
  calc
    (∑ ns : Fin k → Fin (K + 1),
      Q * Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) * Real.sqrt B) =
        (Q * Real.sqrt B) *
          ∑ ns : Fin k → Fin (K + 1),
            Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ns _
      ring
    _ ≤ (Q * Real.sqrt B) *
        ((1 - Real.exp (-(c / ((k : ℝ) + 1))))⁻¹ ^ k * Real.exp (-c * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hQ (Real.sqrt_nonneg _))
    _ = _ := by ring

end HighDimensionalNeumannPolya
