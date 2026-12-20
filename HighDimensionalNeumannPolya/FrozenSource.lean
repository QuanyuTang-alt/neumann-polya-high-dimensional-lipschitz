module

public import HighDimensionalNeumannPolya.TrialIndex

/-!
Operator interpretation of the manuscript's frozen numerator.
The double momentum commutator represents the factor
`|ξ - η|²` in its kernel. The algebraic equivalence is proved here;
the integral-kernel identification of the position Gram operator is
a separate Fourier statement.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators NNReal ENNReal

namespace HighDimensionalNeumannPolya.FrozenTrial

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K] {d : ℕ}

def kinetic (Ξ : Fin d → H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ i : Fin d, Ξ i * Ξ i

def radialX (Ξ : Fin d → H →L[ℂ] H) (G : H →L[ℂ] H) (p t : ℝ) :
    H →L[ℂ] H :=
  ((p + t : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H + G - kinetic Ξ

def doubleCommutator (P : H →L[ℂ] H) (Ξ : Fin d → H →L[ℂ] H) :
    H →L[ℂ] H :=
  ∑ i : Fin d, (Ξ i * Ξ i * P + P * (Ξ i * Ξ i) - (2 : ℂ) • (Ξ i * P * Ξ i))

def sourceNumerator (F : H →L[ℂ] K) (K₀ G : H →L[ℂ] H)
    (Ξ : Fin d → H →L[ℂ] H) (p t : ℝ) : H →L[ℂ] H :=
  let P := gram F
  let X := radialX Ξ G p t
  X * K₀ * P * K₀ + K₀ * P * X * K₀ - K₀ * P * (K₀ * K₀) * P * K₀ +
    K₀ * doubleCommutator P Ξ * K₀

theorem gram_composition (F : H →L[ℂ] K) (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) :
    gram (F.comp A) = A * gram F * A := by
  simp only [gram, ContinuousLinearMap.adjoint_comp,
    hA.isSymmetric.clm_adjoint_eq, ContinuousLinearMap.comp_assoc]
  rfl

theorem gram_composition_momentum (F : H →L[ℂ] K) (K₀ A : H →L[ℂ] H)
    (hK : IsSelfAdjoint K₀) (hA : IsSelfAdjoint A) (hc : Commute K₀ A) :
    gram ((F.comp K₀).comp A) = K₀ * A * gram F * A * K₀ := by
  rw [gram_composition _ _ hA, gram_composition _ _ hK]
  calc
    A * (K₀ * gram F * K₀) * A = (A * K₀) * gram F * (K₀ * A) := by
      noncomm_ring
    _ = (K₀ * A) * gram F * (A * K₀) :=
      congrArg₂ (fun B C : H →L[ℂ] H => B * gram F * C) hc.eq.symm hc.eq
    _ = _ := by noncomm_ring

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CompleteSpace H] in
theorem commutator_sandwich (P K₀ A : H →L[ℂ] H) (hc : Commute K₀ A) :
    K₀ * (A * A * P + P * (A * A) - (2 : ℂ) • (A * P * A)) * K₀ =
      A * A * (K₀ * P * K₀) + (K₀ * P * K₀) * (A * A) -
        (2 : ℂ) • (K₀ * A * P * A * K₀) := by
  have hsq : K₀ * (A * A) = (A * A) * K₀ := hc.mul_right hc |>.eq
  calc
    _ = (K₀ * (A * A)) * P * K₀ + K₀ * P * ((A * A) * K₀) -
        (2 : ℂ) • (K₀ * A * P * A * K₀) := by
      simp only [mul_sub, mul_add, sub_mul, add_mul, two_smul]
      noncomm_ring
    _ = _ := by
      have hl := congrArg (fun B : H →L[ℂ] H => B * P * K₀) hsq
      have hr := congrArg (fun B : H →L[ℂ] H => K₀ * P * B) hsq.symm
      rw [hl, hr]
      noncomm_ring

theorem sourceNumerator_eq (F : H →L[ℂ] K) (K₀ G : H →L[ℂ] H)
    (Ξ : Fin d → H →L[ℂ] H) (hK : IsSelfAdjoint K₀)
    (hΞ : ∀ i, IsSelfAdjoint (Ξ i)) (hKG : Commute K₀ G)
    (hKΞ : ∀ i, Commute K₀ (Ξ i)) (p t : ℝ) :
    sourceNumerator F K₀ G Ξ p t = numerator (F.comp K₀) Ξ G p t := by
  let P := gram F
  let C := K₀ * P * K₀
  have hid : ContinuousLinearMap.id ℂ H = (1 : H →L[ℂ] H) := rfl
  have hKQ : Commute K₀ (kinetic Ξ) := by
    apply Commute.sum_right
    intro i _
    exact (hKΞ i).mul_right (hKΞ i)
  have hKX : radialX Ξ G p t * K₀ = K₀ * radialX Ξ G p t := by
    simp only [radialX, hid, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    rw [hKG.eq, hKQ.eq]
  have hsum :
      K₀ * doubleCommutator P Ξ * K₀ =
        kinetic Ξ * C + C * kinetic Ξ -
          (2 : ℂ) • ∑ i : Fin d, K₀ * Ξ i * P * Ξ i * K₀ := by
    simp only [doubleCommutator, Finset.mul_sum, Finset.sum_mul]
    simp_rw [commutator_sandwich P K₀ _ (hKΞ _)]
    simp only [kinetic, C, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.smul_sum, Finset.sum_mul, Finset.mul_sum]
  have hgram : gram (F.comp K₀) = C := gram_composition F K₀ hK
  have hgi : ∀ i, gram ((F.comp K₀).comp (Ξ i)) = K₀ * Ξ i * P * Ξ i * K₀ :=
    fun i => gram_composition_momentum F K₀ (Ξ i) hK (hΞ i) (hKΞ i)
  change radialX Ξ G p t * K₀ * P * K₀ + K₀ * P * radialX Ξ G p t * K₀ -
    K₀ * P * (K₀ * K₀) * P * K₀ + K₀ * doubleCommutator P Ξ * K₀ = _
  rw [hsum]
  have hfirst : radialX Ξ G p t * K₀ * P * K₀ = radialX Ξ G p t * C := by
    dsimp only [C]
    noncomm_ring
  have hsecond : K₀ * P * radialX Ξ G p t * K₀ = C * radialX Ξ G p t := by
    rw [mul_assoc (K₀ * P), hKX]
    dsimp only [C]
    noncomm_ring
  have hthird : K₀ * P * (K₀ * K₀) * P * K₀ = C * C := by
    dsimp only [C]
    noncomm_ring
  rw [hfirst, hsecond, hthird]
  simp only [numerator, hgram, hgi, radialX, hid, sub_mul, mul_sub, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, two_smul]
  module

end HighDimensionalNeumannPolya.FrozenTrial

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)
open TopologicalSpace

variable {d : ℕ}

theorem source_frozenNumerator_eq (Ω : Opens (Point d)) (R : ℝ≥0)
    (k g : FrequencyWeight d R) (p t : ℝ) :
    FrozenTrial.sourceNumerator (coefficientRestriction Ω R) k.operator g.operator
      (momentum R) p t = frozenNumerator Ω R k g p t :=
  FrozenTrial.sourceNumerator_eq (coefficientRestriction Ω R) k.operator g.operator
    (momentum R) k.operator_selfAdjoint (momentum_selfAdjoint R)
    (k.operator_commute g) k.operator_commute_momentum p t

theorem source_frozen_index_le_count (Ω : Opens (Point d))
    (hfinite : MeasureTheory.volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k g mc : FrequencyWeight d R) (p t l : ℝ) (hp : 0 < p)
    (hl : 0 ≤ l) (hmc : ∀ ξ, 0 ≤ mc.symbol ξ) (r : Point d) :
    operatorPositiveIndex
      (FrozenTrial.sourceNumerator (coefficientRestriction Ω R) k.operator g.operator
        (momentum R) p t - frozenDenominator R g t r * frozenDenominator R g t r -
        (l : ℂ) • mc.operator) ≤ count Ω p := by
  rw [source_frozenNumerator_eq]
  exact penalized_frozen_index_le_count Ω hfinite R k g mc p t l hp hl hmc r

end HighDimensionalNeumannPolya.ComplexNeumann
