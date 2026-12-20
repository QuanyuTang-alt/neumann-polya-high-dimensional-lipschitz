module

public import HighDimensionalNeumannPolya.GramTrace
public import HighDimensionalNeumannPolya.SourceTrial

/-!
Trace-class properties of the actual finite-frequency trial numerator.
The coefficient Gram trace has the manuscript's exact Fourier-volume
normalization, and the numerator is a finite sum of trace-ideal products.
This establishes no high-dimensional relative comparison estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace BigOperators NNReal

namespace HighDimensionalNeumannPolya

namespace FrozenTrial

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K] [SeparableSpace K] {d : ℕ}

theorem gram_isTraceClass {T : H →L[ℂ] K} (hT : IsHilbertSchmidt T) :
    IsTraceClass (gram T) := hilbertSchmidt_adjoint_comp_isTraceClass hT hT

theorem gram_nuclearNorm {T : H →L[ℂ] K} (hT : IsHilbertSchmidt T) :
    nuclearNorm (gram T) = hilbertSchmidtSq T := nuclearNorm_adjoint_comp_self hT

theorem gram_operatorTrace {T : H →L[ℂ] K} (hT : IsHilbertSchmidt T) :
    operatorTrace (gram T) = ((hilbertSchmidtSq T).toReal : ℂ) :=
  operatorTrace_adjoint_comp_self hT

theorem numerator_isTraceClass {T : H →L[ℂ] K} (hT : IsHilbertSchmidt T)
    (Ξ : Fin d → H →L[ℂ] H) (G : H →L[ℂ] H) (p t : ℝ) :
    IsTraceClass (numerator T Ξ G p t) := by
  have hC := gram_isTraceClass hT
  have hsum : IsTraceClass (∑ i : Fin d, gram (T.comp (Ξ i))) :=
    IsTraceClass.finset_sum _ _ (fun i _ => gram_isTraceClass (hT.comp_right (Ξ i)))
  simpa only [numerator, ContinuousLinearMap.mul_def] using
    (((((hC.smul (((2 * (p + t) : ℝ) : ℂ))).add (hC.comp_left G)).add
      (hC.comp_right G)).sub (hsum.smul (2 : ℂ))).sub (hC.comp_left (gram T)))

end FrozenTrial

namespace ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

instance (Ω : Opens (Point d)) : SecondCountableTopology (L2 Ω) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

theorem coefficientGram_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    IsTraceClass (FrozenTrial.gram (coefficientRestriction Ω R)) :=
  FrozenTrial.gram_isTraceClass (restriction_hilbertSchmidtSq_lt_top Ω hfinite R)

theorem weightedGram_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) (a : FrequencyWeight d R) :
    IsTraceClass (FrozenTrial.gram (weightedRestriction Ω R a)) :=
  FrozenTrial.gram_isTraceClass (weightedRestriction_hilbertSchmidtSq_lt_top Ω hfinite a)

theorem coefficientGram_nuclearNorm (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    nuclearNorm (FrozenTrial.gram (coefficientRestriction Ω R)) =
      ENNReal.ofReal (volume.real (Ω : Set (Point d)) *
        volume.real (Metric.closedBall (0 : Point d) R)) := by
  rw [FrozenTrial.gram_nuclearNorm (restriction_hilbertSchmidtSq_lt_top Ω hfinite R),
    restriction_hilbertSchmidtSq_eq Ω hfinite R]

theorem weightedGram_nuclearNorm (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) (a : FrequencyWeight d R) :
    nuclearNorm (FrozenTrial.gram (weightedRestriction Ω R a)) =
      ENNReal.ofReal (volume.real (Ω : Set (Point d)) * a.squareMass) := by
  rw [FrozenTrial.gram_nuclearNorm (weightedRestriction_hilbertSchmidtSq_lt_top Ω hfinite a),
    weightedRestriction_hilbertSchmidtSq_eq Ω hfinite a]

theorem coefficientGram_operatorTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    operatorTrace (FrozenTrial.gram (coefficientRestriction Ω R)) =
      (volume.real (Ω : Set (Point d)) * volume.real (Metric.closedBall (0 : Point d) R) : ℝ) := by
  rw [FrozenTrial.gram_operatorTrace (restriction_hilbertSchmidtSq_lt_top Ω hfinite R),
    restriction_hilbertSchmidtSq_eq Ω hfinite R, ENNReal.toReal_ofReal (by positivity)]

theorem weightedGram_operatorTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) (a : FrequencyWeight d R) :
    operatorTrace (FrozenTrial.gram (weightedRestriction Ω R a)) =
      (volume.real (Ω : Set (Point d)) * a.squareMass : ℝ) := by
  rw [FrozenTrial.gram_operatorTrace (weightedRestriction_hilbertSchmidtSq_lt_top Ω hfinite a),
    weightedRestriction_hilbertSchmidtSq_eq Ω hfinite a,
    ENNReal.toReal_ofReal (mul_nonneg (measureReal_nonneg) a.squareMass_nonnegative)]

theorem frozenNumerator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k g : FrequencyWeight d R) (p t : ℝ) :
    IsTraceClass (frozenNumerator Ω R k g p t) :=
  FrozenTrial.numerator_isTraceClass
    (weightedRestriction_hilbertSchmidtSq_lt_top Ω hfinite k) _ _ _ _

end ComplexNeumann

end HighDimensionalNeumannPolya
