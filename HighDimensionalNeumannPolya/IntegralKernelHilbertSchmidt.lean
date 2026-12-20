module

public import HighDimensionalNeumannPolya.CountableHilbertBasis
public import HighDimensionalNeumannPolya.Heat
public import Mathlib.MeasureTheory.Integral.Prod

/-!
The intrinsic Hilbert--Schmidt norm of an actual operator with Hilbert
space evaluation rows. Parseval and Tonelli give the norm formula.
In particular, an integral kernel's squared integral is identified
with the operator norm formula rather than used as its definition.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem hilbertSchmidtSq_eq_lintegral_rows {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (A : H →L[ℂ] FreeL2 d) (r : Point d → H)
    (hrow : ∀ f : H, A f =ᵐ[volume] fun ξ => ⟪r ξ, f⟫_ℂ) :
    hilbertSchmidtSq A = ∫⁻ ξ : Point d, ENNReal.ofReal (‖r ξ‖ ^ 2) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let := orthonormal_countable b.orthonormal
  rw [hilbertSchmidtSq_eq_hilbertBasis_tsum A b]
  have hi (i : ι) : ENNReal.ofReal (‖A (b i)‖ ^ 2) =
      ∫⁻ ξ : Point d, ENNReal.ofReal (‖A (b i) ξ‖ ^ 2) := by
    rw [← integral_norm_sq]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  simp_rw [hi]
  have hm (i : ι) : AEMeasurable
      (fun ξ : Point d => ENNReal.ofReal (‖A (b i) ξ‖ ^ 2)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable (A (b i))).norm.pow 2).aemeasurable
  rw [← lintegral_tsum hm]
  apply lintegral_congr_ae
  have hall : ∀ᵐ ξ ∂volume, ∀ i : ι, A (b i) ξ = ⟪r ξ, b i⟫_ℂ :=
    ae_all_iff.mpr fun i => hrow (b i)
  filter_upwards [hall] with ξ hξ
  calc
    _ = ∑' i : ι, ENNReal.ofReal (‖⟪b i, r ξ⟫_ℂ‖ ^ 2) := by
      apply tsum_congr
      intro i
      rw [hξ i, norm_inner_symm]
    _ = _ := hilbertBasis_tsum_ofReal_norm_inner_sq b (r ξ)

def integralKernelRow (K : Point d → ℂ)
    (hK : MemLp (fun η => (starRingEnd ℂ) (K η)) 2 volume) : FreeL2 d :=
  hK.toLp _

theorem integralKernelRow_coeFn (K : Point d → ℂ)
    (hK : MemLp (fun η => (starRingEnd ℂ) (K η)) 2 volume) :
    integralKernelRow K hK =ᵐ[volume] fun η => (starRingEnd ℂ) (K η) :=
  hK.coeFn_toLp

theorem inner_integralKernelRow (K : Point d → ℂ)
    (hK : MemLp (fun η => (starRingEnd ℂ) (K η)) 2 volume) (f : FreeL2 d) :
    ⟪integralKernelRow K hK, f⟫_ℂ = ∫ η, K η * f η := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [integralKernelRow_coeFn K hK] with η hη
  rw [hη]
  simp only [RCLike.inner_apply, starRingEnd_self_apply]
  exact mul_comm _ _

theorem integralKernelRow_norm_sq (K : Point d → ℂ)
    (hK : MemLp (fun η => (starRingEnd ℂ) (K η)) 2 volume) :
    ENNReal.ofReal (‖integralKernelRow K hK‖ ^ 2) =
      ∫⁻ η : Point d, ENNReal.ofReal (‖K η‖ ^ 2) := by
  rw [← integral_norm_sq,
    ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [integralKernelRow_coeFn K hK] with η hη
  rw [hη, Complex.norm_conj]

theorem hilbertSchmidtSq_eq_lintegral_kernel (A : FreeL2 d →L[ℂ] FreeL2 d)
    (K : Point d → Point d → ℂ)
    (hK : ∀ ξ, MemLp (fun η => (starRingEnd ℂ) (K ξ η)) 2 volume)
    (hrow : ∀ f : FreeL2 d, A f =ᵐ[volume] fun ξ => ∫ η, K ξ η * f η) :
    hilbertSchmidtSq A =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal (‖K ξ η‖ ^ 2) := by
  rw [hilbertSchmidtSq_eq_lintegral_rows A (fun ξ => integralKernelRow (K ξ) (hK ξ))
    (fun f => by simpa only [inner_integralKernelRow] using hrow f)]
  simp_rw [integralKernelRow_norm_sq]

end HighDimensionalNeumannPolya
