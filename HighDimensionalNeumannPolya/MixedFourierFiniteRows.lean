module

public import HighDimensionalNeumannPolya.MixedFourierTrace
public import HighDimensionalNeumannPolya.FiniteKernelRows

/-!
The exact Hilbert--Schmidt square of a finite sum of mixed Fourier
factors. The finite sum stays inside the squared absolute value:
this retains directional cancellation instead of summing norms.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem mixedFourierFactor_finset_hilbertSchmidtSq {ι : Type*} (s : Finset ι)
    (a m : ι → BoundedSymbol (Point d))
    (hm : ∀ i ∈ s, MemLp (m i).symbol 2 volume) :
    hilbertSchmidtSq (∑ i ∈ s, mixedFourierFactor (a i) (m i)) =
      ∫⁻ x : Point d, ∫⁻ ξ : Point d,
        ENNReal.ofReal (‖∑ i ∈ s, (a i).symbol x * (m i).symbol ξ‖ ^ 2) := by
  classical
  let r (i : ι) : Point d → FreeL2 d :=
    if hi : i ∈ s then mixedFourierRow (a i) (m i) (hm i hi) else fun _ => 0
  have hr (i : ι) (hi : i ∈ s) : ∀ v,
      mixedFourierFactor (a i) (m i) v =ᵐ[volume] fun x => ⟪r i x, v⟫_ℂ := by
    simpa only [r, dite_eq_left hi] using mixedFourierFactor_rows (a i) (m i) (hm i hi)
  have hk (i : ι) (hi : i ∈ s) : ∀ x,
      r i x =ᵐ[volume] fun ξ => (starRingEnd ℂ) (mixedFourierKernel (a i) (m i) x ξ) := by
    simpa only [r, dite_eq_left hi] using mixedFourierRow_conj_kernel (a i) (m i) (hm i hi)
  rw [hilbertSchmidtSq_of_rows_kernel _ (fun x => ∑ i ∈ s, r i x)
    (fun x ξ => ∑ i ∈ s, mixedFourierKernel (a i) (m i) x ξ)
    (operatorFinsetSum_rows s _ r hr) (rowFinsetSum_conj_kernel s r _ hk)]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro ξ
  have he : (∑ i ∈ s, mixedFourierKernel (a i) (m i) x ξ) =
      translationPhase ξ x * ∑ i ∈ s, (a i).symbol x * (m i).symbol ξ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold mixedFourierKernel
    ring
  rw [he, norm_mul, norm_translationPhase, one_mul]

end HighDimensionalNeumannPolya
