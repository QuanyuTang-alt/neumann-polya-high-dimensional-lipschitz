module

public import HighDimensionalNeumannPolya.WeightedCommutatorFactors

/-!
Endpoint-weight control of a square-root sandwich. Hilbert rows supply
the measurability needed to split the two endpoint integrals; no
pointwise measurable choice of an operator kernel is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem hilbertRows_normSq_aemeasurable (A : FreeL2 d →L[ℂ] FreeL2 d)
    (a : Point d → FreeL2 d)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ) :
    AEMeasurable (fun ξ => ENNReal.ofReal (‖a ξ‖ ^ 2)) volume := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (FreeL2 d)
  let := orthonormal_countable b.orthonormal
  have hm (i : ι) : AEMeasurable
      (fun ξ => ENNReal.ofReal (‖A (b i) ξ‖ ^ 2)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable (A (b i))).norm.pow 2).aemeasurable
  have hs : AEMeasurable
      (fun ξ => ∑' i : ι, ENNReal.ofReal (‖A (b i) ξ‖ ^ 2)) volume :=
    AEMeasurable.tsum hm
  apply hs.congr
  have hall := ae_all_iff.mpr (fun i : ι => hrow (b i))
  filter_upwards [hall] with ξ hξ
  calc
    _ = ∑' i : ι, ENNReal.ofReal (‖⟪b i, a ξ⟫_ℂ‖ ^ 2) := by
      apply tsum_congr
      intro i
      rw [hξ i, norm_inner_symm]
    _ = _ := hilbertBasis_tsum_ofReal_norm_inner_sq b (a ξ)

theorem row_normSq_eq_lintegral_kernel (a : FreeL2 d) (K : Point d → ℂ)
    (hK : a =ᵐ[volume] fun η => (starRingEnd ℂ) (K η)) :
    ENNReal.ofReal (‖a‖ ^ 2) = ∫⁻ η, ENNReal.ofReal (‖K η‖ ^ 2) := by
  rw [← integral_norm_sq, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [hK] with η hk
  rw [hk, Complex.norm_conj]

theorem multiplierSandwich_hilbertSchmidtSq_endpoint_scaled_le
    (k u x : BoundedSymbol (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d)
    (a : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    {C : ℝ} (hC : 0 ≤ C)
    (hkx : ∀ ξ η, ‖k.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 ≤
      C * (‖x.symbol ξ‖ ^ 2 + ‖x.symbol η‖ ^ 2)) :
    hilbertSchmidtSq ((k.operator volume).comp (A.comp (u.operator volume))) ≤
      ENNReal.ofReal C * (hilbertSchmidtSq ((x.operator volume).comp A) +
        hilbertSchmidtSq (A.comp (x.operator volume))) := by
  let l := multiplierSandwichRow x unitSymbol a
  let r := multiplierSandwichRow unitSymbol x a
  have hlrow : ∀ f, (x.operator volume).comp A f =ᵐ[volume] fun ξ => ⟪l ξ, f⟫_ℂ := by
    simpa only [unitSymbol_operator, ContinuousLinearMap.comp_id] using
      multiplierSandwich_rows x unitSymbol A a hrow
  have hrrow : ∀ f, A.comp (x.operator volume) f =ᵐ[volume] fun ξ => ⟪r ξ, f⟫_ℂ := by
    simpa only [unitSymbol_operator, ContinuousLinearMap.id_comp] using
      multiplierSandwich_rows unitSymbol x A a hrow
  have hlK (ξ : Point d) : l ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (x.symbol ξ * K ξ η) := by
    apply (multiplierSandwichRow_coeFn x unitSymbol a K hK ξ).trans
    exact Filter.Eventually.of_forall fun η => by
      change (starRingEnd ℂ) (x.symbol ξ * K ξ η * 1) = _
      rw [mul_one]
  have hrK (ξ : Point d) : r ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (K ξ η * x.symbol η) := by
    apply (multiplierSandwichRow_coeFn unitSymbol x a K hK ξ).trans
    exact Filter.Eventually.of_forall fun η => by
      change (starRingEnd ℂ) (1 * K ξ η * x.symbol η) = _
      rw [one_mul]
  have hm (ξ : Point d) : AEMeasurable
      (fun η => ENNReal.ofReal (‖x.symbol ξ * K ξ η‖ ^ 2)) volume := by
    apply (ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable (l ξ)).norm.pow 2).aemeasurable).congr
    filter_upwards [hlK ξ] with η hk
    dsimp only [Function.comp_apply, Pi.pow_apply]
    rw [hk, Complex.norm_conj]
  have houter : AEMeasurable
      (fun ξ => ∫⁻ η, ENNReal.ofReal (‖x.symbol ξ * K ξ η‖ ^ 2)) volume := by
    simpa only [← row_normSq_eq_lintegral_kernel _ _ (hlK _)] using
      hilbertRows_normSq_aemeasurable _ l hlrow
  rw [multiplierSandwich_hilbertSchmidtSq_eq k u A a K hrow hK,
    hilbertSchmidtSq_of_rows_kernel _ l _ hlrow hlK,
    hilbertSchmidtSq_of_rows_kernel _ r _ hrrow hrK]
  rw [← lintegral_add_left' houter,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  dsimp only
  rw [← lintegral_add_left' (hm ξ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro η
  dsimp only
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  simp only [norm_mul, mul_pow]
  convert mul_le_mul_of_nonneg_right (hkx ξ η) (sq_nonneg ‖K ξ η‖) using 1 <;> ring

theorem multiplierSandwich_hilbertSchmidtSq_endpoint_le
    (k u x : BoundedSymbol (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d)
    (a : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hkx : ∀ ξ η, ‖k.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 ≤
      ‖x.symbol ξ‖ ^ 2 + ‖x.symbol η‖ ^ 2) :
    hilbertSchmidtSq ((k.operator volume).comp (A.comp (u.operator volume))) ≤
      hilbertSchmidtSq ((x.operator volume).comp A) +
        hilbertSchmidtSq (A.comp (x.operator volume)) := by
  simpa only [one_mul, ENNReal.ofReal_one] using
    multiplierSandwich_hilbertSchmidtSq_endpoint_scaled_le k u x A a K hrow hK
      (by norm_num : (0 : ℝ) ≤ 1) (by simpa only [one_mul] using hkx)

end HighDimensionalNeumannPolya
