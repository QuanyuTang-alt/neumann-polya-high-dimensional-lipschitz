module

public import HighDimensionalNeumannPolya.BoundedVectorDensity
public import HighDimensionalNeumannPolya.MixedFourierFiniteRows

/-!
Dimension-free trace estimates for a vector spatial coefficient.
The entire vector is put into one mixed Fourier factor and the
directional momentum square is estimated before spatial integration.
No sum of coordinate-wise trace norm bounds is used.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem memLp_finite_complex_sum {ι : Type*} (s : Finset ι)
    (f : ι → Point d → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    MemLp (fun ξ => ∑ i ∈ s, f i ξ) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply MemLp.ae_eq _ (MemLp.zero (μ := (volume : Measure (Point d))) (ε := ℂ))
    exact Eventually.of_forall fun ξ => by
      simp only [Finset.sum_empty, Pi.zero_apply]
  | @insert i s hi ih =>
    have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    apply MemLp.ae_eq _ ((hf i (Finset.mem_insert_self _ _)).add ht)
    exact Eventually.of_forall fun ξ => by
      change f i ξ + ∑ j ∈ s, f j ξ = ∑ j ∈ insert i s, f j ξ
      exact (Finset.sum_insert (f := fun j => f j ξ) hi).symm

def vectorDensityMixedFactor (q : BoundedVectorDensity d)
    (m : Fin d → BoundedSymbol (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  ∑ i : Fin d, mixedFourierFactor (q.rootComponent i) (m i)

theorem vectorDensityMixedFactor_hilbertSchmidtSq_eq
    (q : BoundedVectorDensity d) (m : Fin d → BoundedSymbol (Point d))
    (hm : ∀ i, MemLp (m i).symbol 2 volume) :
    hilbertSchmidtSq (vectorDensityMixedFactor q m) =
      ∫⁻ x : Point d, ∫⁻ ξ : Point d,
        ENNReal.ofReal (‖∑ i : Fin d, (q.rootVector x i : ℂ) * (m i).symbol ξ‖ ^ 2) := by
  exact mixedFourierFactor_finset_hilbertSchmidtSq Finset.univ
    (fun i => q.rootComponent i) m (fun i _ => hm i)

theorem vectorDensityMixedFactor_hilbertSchmidt_bound
    (q : BoundedVectorDensity d) (hq : Integrable q.value)
    (m : Fin d → BoundedSymbol (Point d)) (hm : ∀ i, MemLp (m i).symbol 2 volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hdir : ∀ v : Point d,
      (∫ ξ : Point d, ‖∑ i : Fin d, (v i : ℂ) * (m i).symbol ξ‖ ^ 2) ≤ M * ‖v‖ ^ 2) :
    IsHilbertSchmidt (vectorDensityMixedFactor q m) ∧
      hilbertSchmidtNorm (vectorDensityMixedFactor q m) ≤
        Real.sqrt (M * ∫ x : Point d, ‖q.value x‖) := by
  have hi (v : Point d) : Integrable (fun ξ : Point d =>
      ‖∑ i : Fin d, (v i : ℂ) * (m i).symbol ξ‖ ^ 2) := by
    have hp := memLp_finite_complex_sum Finset.univ _
      (fun i _ => (hm i).const_mul (v i : ℂ))
    exact (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hb : hilbertSchmidtSq (vectorDensityMixedFactor q m) ≤
      ENNReal.ofReal (M * ∫ x : Point d, ‖q.value x‖) := by
    rw [vectorDensityMixedFactor_hilbertSchmidtSq_eq q m hm,
      ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hq.norm.const_mul M)
        (Eventually.of_forall fun x => mul_nonneg hM (norm_nonneg _))]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal (hi (q.rootVector x))
      (Eventually.of_forall fun ξ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hdir (q.rootVector x)).trans_eq
      (by rw [q.rootVector_norm_sq]))
  have hhs : IsHilbertSchmidt (vectorDensityMixedFactor q m) :=
    hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hhs, Real.sqrt_le_sqrt ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hM (integral_nonneg fun x => norm_nonneg _)))

def vectorDensityEndpointOperator (q : BoundedVectorDensity d)
    (m : Fin d → BoundedSymbol (Point d)) (n : BoundedSymbol (Point d)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ∑ i : Fin d, (m i).conjugate.operator volume *
    fourierConjugateSymbol (q.component i) * n.operator volume

theorem vectorDensityEndpointOperator_factorization (q : BoundedVectorDensity d)
    (m : Fin d → BoundedSymbol (Point d)) (n : BoundedSymbol (Point d)) :
    vectorDensityEndpointOperator q m n =
      (vectorDensityMixedFactor q m).adjoint * mixedFourierFactor q.absoluteRoot n := by
  simp only [vectorDensityEndpointOperator, vectorDensityMixedFactor, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact (mixedFourierFactor_adjoint_product (q.rootComponent i) q.absoluteRoot (m i) n
    (q.component i) (q.root_product i)).symm

theorem vectorDensityEndpointOperator_traceNorm_le
    (q : BoundedVectorDensity d) (hq : Integrable q.value)
    (m : Fin d → BoundedSymbol (Point d)) (n : BoundedSymbol (Point d))
    (hm : ∀ i, MemLp (m i).symbol 2 volume) (hn : MemLp n.symbol 2 volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hdir : ∀ v : Point d,
      (∫ ξ : Point d, ‖∑ i : Fin d, (v i : ℂ) * (m i).symbol ξ‖ ^ 2) ≤ M * ‖v‖ ^ 2) :
    IsTraceClass (vectorDensityEndpointOperator q m n) ∧
      traceNorm (vectorDensityEndpointOperator q m n) ≤
        Real.sqrt M * Real.sqrt (∫ ξ : Point d, ‖n.symbol ξ‖ ^ 2) *
          ∫ x : Point d, ‖q.value x‖ := by
  obtain ⟨hA, hAb⟩ := vectorDensityMixedFactor_hilbertSchmidt_bound q hq m hm hM hdir
  have ha := (q.roots_memLp hq).1
  have hB := mixedFourierFactor_isHilbertSchmidt q.absoluteRoot n ha hn
  rw [vectorDensityEndpointOperator_factorization]
  refine ⟨hilbertSchmidt_mul_isTraceClass hA.adjoint hB,
    (traceNorm_hilbertSchmidt_mul_le hA.adjoint hB).trans ?_⟩
  rw [hilbertSchmidtNorm_adjoint]
  apply (mul_le_mul_of_nonneg_right hAb (hilbertSchmidtNorm_nonneg _)).trans_eq
  rw [mixedFourierFactor_hilbertSchmidtNorm _ _ ha hn, Real.sqrt_mul hM]
  simp_rw [q.absoluteRoot_norm_sq]
  have hs := Real.sq_sqrt (integral_nonneg (μ := volume) fun x => norm_nonneg (q.value x))
  calc
    _ = Real.sqrt M * Real.sqrt (∫ ξ : Point d, ‖n.symbol ξ‖ ^ 2) *
      (Real.sqrt (∫ x : Point d, ‖q.value x‖) ^ 2) := by ring
    _ = _ := by rw [hs]

end HighDimensionalNeumannPolya
