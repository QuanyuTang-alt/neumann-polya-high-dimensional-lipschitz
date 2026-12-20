module

public import HighDimensionalNeumannPolya.GridCountLimit

/-! Finite families of operators have a common choice of protecting
threshold offsets, independent of all auxiliary parameters. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}

namespace RowApproximation
variable {ι : Type} [Fintype ι] {M N : ι → GridSequence R}
  {T S : ι → FreeL2 d →L[ℂ] FreeL2 d}

theorem common_error (h : ∀ i, RowApproximation R (M i) (T i)) (hf : Fine R)
    (ε : ℝ≥0) (ht : 0 < t) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧
      ∀ i n, (R n).err (M i n) (T i) ε t ≤ r n := by
  refine ⟨fun n => ∑ i, (R n).err (M i n) (T i) ε t,?_,
    fun n => Finset.sum_nonneg fun i _ => (R n).err_nonneg _ _ _ ht,fun i n => ?_⟩
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => (h i).limit.err hf ε t)
  exact Finset.single_le_sum (f:=fun i => (R n).err (M i n) (T i) ε t)
    (fun j _ => (R n).err_nonneg _ _ _ ht) (Finset.mem_univ _)

theorem collective (h : ∀ i, RowApproximation R (M i) (T i))
    (k : ∀ i, RowApproximation R (N i) (S i)) (hf : Fine R)
    (hd : 1 ≤ (d:ℝ)/2) (hε : 0 < (ε:ℝ)) (ht : 0 < t) (hl : 0 < l) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧
      Tendsto (fun n => (∑ i, (R n).mean ε t (l + r n) (M i n)) -
        ∑ i, (R n).mean ε t (l + r n) (N i n)) atTop
        (𝓝 ((∑ i, meanCount ε ht l (T i)) - ∑ i, meanCount ε ht l (S i))) := by
  obtain ⟨r,hr,hrp,hM⟩ := common_error h hf ε ht
  obtain ⟨s,hs,hsp,hN⟩ := common_error k hf ε ht
  have hu : Tendsto (fun n => r n + s n) atTop (𝓝 0) := by simpa using hr.add hs
  refine ⟨_,hu,fun n => add_nonneg (hrp n) (hsp n),Tendsto.sub ?_ ?_⟩
  · exact tendsto_finsetSum _ (fun i _ => ((h i).average hd hε ht hl
      (fun n => (hM i n).trans (le_add_of_nonneg_right (hsp n))) hu).2)
  exact tendsto_finsetSum _ (fun i _ => ((k i).average hd hε ht hl
    (fun n => (hN i n).trans (le_add_of_nonneg_left (hrp n))) hu).2)

omit [Fintype ι] in
theorem integrable (h : ∀ i, RowApproximation R (M i) (T i)) (hf : Fine R)
    (hd : 1 ≤ (d:ℝ)/2) (hε : 0 < (ε:ℝ)) (ht : 0 < t) (hl : 0 < l) (i : ι) :
    Integrable (rowCount ht (T i) l) (admissibleLaw d ε) :=
  ((h i).average hd hε ht hl (fun _ => le_rfl) ((h i).limit.err hf ε t)).1

end RowApproximation
end HighDimensionalNeumannPolya
