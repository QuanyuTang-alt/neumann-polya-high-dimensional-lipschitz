module

public import HighDimensionalNeumannPolya.WholeSpaceBlock
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The actual bounded-operator wave exponential. Its derivative and
Duhamel formula are proved in operator norm. Self-adjoint generators
give unitary exponentials, including on a trivial Hilbert space.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _

def operatorWave (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp (t • (Complex.I • A))

@[simp] theorem operatorWave_zero (A : H →L[ℂ] H) : operatorWave A 0 = 1 := by
  simp [operatorWave]

theorem operatorWave_continuous (A : H →L[ℂ] H) : Continuous (operatorWave A) := by
  unfold operatorWave
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

theorem operatorWave_hasDerivAt (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (operatorWave A) (Complex.I • (operatorWave A t * A)) t := by
  convert hasDerivAt_exp_smul_const (Complex.I • A) t using 1 <;> try rfl
  simp only [operatorWave, Algebra.mul_smul_comm]

theorem operatorWave_hasDerivAt' (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (operatorWave A) (Complex.I • (A * operatorWave A t)) t := by
  convert hasDerivAt_exp_smul_const' (Complex.I • A) t using 1 <;> rfl

theorem operatorWave_mem_unitary {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) :
    operatorWave A t ∈ unitary (H →L[ℂ] H) := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  simp only [skewAdjoint.mem_iff, star_smul, star_trivial, Complex.star_def,
    Complex.conj_I, hA.star_eq, neg_smul, smul_neg]

theorem norm_operatorWave_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) :
    ‖operatorWave A t‖ ≤ 1 := by
  by_cases hH : Subsingleton H
  · let := hH
    have hzero : operatorWave A t = 0 := Subsingleton.elim _ _
    simp [hzero]
  · let : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    exact (CStarRing.norm_of_mem_unitary (operatorWave_mem_unitary hA t)).le

theorem operatorWave_add (A : H →L[ℂ] H) (s t : ℝ) :
    operatorWave A (s + t) = operatorWave A s * operatorWave A t := by
  unfold operatorWave
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (Complex.I • A)).smul_left s).smul_right t)

theorem operatorWave_duhamel_derivative (A B : H →L[ℂ] H) (u r : ℝ) :
    HasDerivAt
      (fun s : ℝ => operatorWave A ((1 - s) * u) * operatorWave B (s * u))
      (-((u : ℂ) * Complex.I) •
        (operatorWave A ((1 - r) * u) * (A - B) * operatorWave B (r * u))) r := by
  have h₁ := (operatorWave_hasDerivAt A ((1 - r) * u)).scomp r
    (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).mul_const u)
  have h₂ := (operatorWave_hasDerivAt' B (r * u)).scomp r
    ((hasDerivAt_id r).mul_const u)
  convert h₁.mul h₂ using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.sub_apply, id_eq, zero_sub, one_mul, neg_one_mul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [← smul_assoc (-u) Complex.I, ← smul_assoc u Complex.I]
  simp only [Complex.real_smul, neg_smul, mul_sub, sub_mul, smul_sub, mul_assoc]
  abel

theorem operatorWave_duhamel (A B : H →L[ℂ] H) (u : ℝ) :
    operatorWave A u - operatorWave B u =
      ((u : ℂ) * Complex.I) •
        ∫ r in (0 : ℝ)..1,
          operatorWave A ((1 - r) * u) * (A - B) * operatorWave B (r * u) := by
  have hc : Continuous (fun r : ℝ =>
      operatorWave A ((1 - r) * u) * (A - B) * operatorWave B (r * u)) :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous B).comp (continuous_id.mul continuous_const))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => operatorWave_duhamel_derivative A B u r)
    (((continuous_const (y := -((u : ℂ) * Complex.I))).smul hc).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h
  simp only [sub_zero, one_mul, sub_self, zero_mul, operatorWave_zero, mul_one,
    neg_smul] at h
  exact (neg_sub _ _).symm.trans (neg_eq_iff_eq_neg.mp h).symm

theorem operatorWave_intertwiner_derivative (A B J : H →L[ℂ] H) (u r : ℝ) :
    HasDerivAt (fun s : ℝ =>
      operatorWave A ((1 - s) * u) * J * operatorWave B (s * u))
      (-((u : ℂ) * Complex.I) •
        (operatorWave A ((1 - r) * u) * (A * J - J * B) *
          operatorWave B (r * u))) r := by
  have h₁ := (operatorWave_hasDerivAt A ((1 - r) * u)).scomp r
    (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).mul_const u)
  have h₂ := (operatorWave_hasDerivAt' B (r * u)).scomp r
    ((hasDerivAt_id r).mul_const u)
  convert (h₁.mul_const J).mul h₂ using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.sub_apply, id_eq, zero_sub, one_mul, neg_one_mul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [← smul_assoc (-u) Complex.I, ← smul_assoc u Complex.I]
  simp only [Complex.real_smul, neg_smul, mul_sub, sub_mul, smul_sub, mul_assoc]
  abel

theorem operatorWave_intertwiner_duhamel (A B J : H →L[ℂ] H) (u : ℝ) :
    operatorWave A u * J - J * operatorWave B u =
      ((u : ℂ) * Complex.I) • ∫ r in (0 : ℝ)..1,
        operatorWave A ((1 - r) * u) * (A * J - J * B) *
          operatorWave B (r * u) := by
  have hc : Continuous (fun r : ℝ =>
      operatorWave A ((1 - r) * u) * (A * J - J * B) * operatorWave B (r * u)) :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous B).comp (continuous_id.mul continuous_const))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => operatorWave_intertwiner_derivative A B J u r)
    (((continuous_const (y := -((u : ℂ) * Complex.I))).smul hc).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h
  simp only [sub_zero, one_mul, sub_self, zero_mul, operatorWave_zero, mul_one,
    neg_smul] at h
  exact (neg_sub _ _).symm.trans (neg_eq_iff_eq_neg.mp h).symm

end HighDimensionalNeumannPolya
