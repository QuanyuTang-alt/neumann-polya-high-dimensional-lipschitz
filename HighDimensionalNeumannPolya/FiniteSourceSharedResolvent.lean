module

public import HighDimensionalNeumannPolya.DiagonalSharedResolventCorrection
public import HighDimensionalNeumannPolya.SignedSourceFiniteEstimates
public import HighDimensionalNeumannPolya.SourceSupportedScalarTrace

/-!
Finite source columns are transferred to the inverse of their whole
sum. Every column uses the same scalar source `v`. The correction has
linear cardinality loss; its trace has quadratic cardinality loss.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem SourceFiniteProductEstimates.hilbertSchmidt_le
    {Ω : Opens (Point d)} {hfinite : volume (Ω : Set (Point d)) < ∞}
    {τ : ℝ≥0} {hτ : 0 < τ} {ε : ℝ≥0} {t B : ℝ}
    {a x h f v : SupportedComplexSourceFactor ε t d}
    (he : SourceFiniteProductEstimates Ω hfinite hτ a x h f v B) (i : Fin 4) :
    hilbertSchmidtNorm (sourceFiniteHSProducts Ω hτ a x h f v i) ≤
      B * Real.sqrt (relativeHeatMass Ω hfinite) :=
  (Finset.single_le_sum (fun _ _ => hilbertSchmidtNorm_nonneg _)
    (Finset.mem_univ i)).trans he.hilbertSchmidt_sum

theorem SourceFiniteProductEstimates.trace_le
    {Ω : Opens (Point d)} {hfinite : volume (Ω : Set (Point d)) < ∞}
    {τ : ℝ≥0} {hτ : 0 < τ} {ε : ℝ≥0} {t B : ℝ}
    {a x h f v : SupportedComplexSourceFactor ε t d}
    (he : SourceFiniteProductEstimates Ω hfinite hτ a x h f v B) (i : Fin 2) :
    ‖operatorTrace (sourceFiniteTraceProducts Ω hτ a x h v i)‖ ≤
      B * relativeHeatMass Ω hfinite :=
  (Finset.single_le_sum
    (fun j _ => norm_nonneg (operatorTrace (sourceFiniteTraceProducts Ω hτ a x h v j)))
    (Finset.mem_univ i)).trans he.trace_sum

theorem finiteSourceShared_weighted_correction
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t B K : ℝ}
    (s : Finset ι) (a x : ι → SupportedComplexSourceFactor ε t d)
    (h f v : SupportedComplexSourceFactor ε t d) (hK : 0 ≤ K)
    (he : ∀ n ∈ s, SourceFiniteProductEstimates Ω hfinite hτ (a n) (x n) h f v B)
    (α : ℂ)
    (hT : IsUnit (1 - α • ∑ n ∈ s, sourceThreeWeightNumerator Ω hτ (a n) (x n) h))
    (hν : IsUnit (1 - α • ∑ n ∈ s, threeWeightReference
      ((a n).symbol.operator volume) ((x n).symbol.operator volume) (h.symbol.operator volume)))
    (hG : relativeResolvent (α • ∑ n ∈ s, threeWeightReference
      ((a n).symbol.operator volume) ((x n).symbol.operator volume) (h.symbol.operator volume)) =
        1 + v.symbol.operator volume)
    (hF : IsUnit (1 + f.symbol.operator volume))
    (hFi : ‖Ring.inverse (1 + f.symbol.operator volume)‖ ≤ 1)
    (hR : ‖Ring.inverse (1 + f.symbol.operator volume) *
      relativeResolvent (α • ∑ n ∈ s, sourceThreeWeightNumerator Ω hτ (a n) (x n) h) *
        Ring.inverse (1 + f.symbol.operator volume)‖ ≤ K) :
    let F := 1 + f.symbol.operator volume
    let D := Ring.inverse F *
      (relativeResolvent (α • ∑ n ∈ s, sourceThreeWeightNumerator Ω hτ (a n) (x n) h) -
        1 - positionProjection Ω * v.symbol.operator volume) * Ring.inverse F
    IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤
      2 * ‖α‖ * K * s.card * B * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hone : ContinuousLinearMap.id ℂ (FreeL2 d) = (1 : FreeL2 d →L[ℂ] FreeL2 d) := by
    ext u
    rfl
  have h₁ (n : ι) (hn : n ∈ s) : IsHilbertSchmidt
      ((1 + f.symbol.operator volume) *
        (sourceThreeWeightNumerator Ω hτ (a n) (x n) h * positionProjection Ω -
          positionProjection Ω * threeWeightReference ((a n).symbol.operator volume)
            ((x n).symbol.operator volume) (h.symbol.operator volume)) *
              relativeResolvent (α • ∑ m ∈ s, threeWeightReference
                ((a m).symbol.operator volume) ((x m).symbol.operator volume)
                  (h.symbol.operator volume))) ∧
      hilbertSchmidtNorm ((1 + f.symbol.operator volume) *
        (sourceThreeWeightNumerator Ω hτ (a n) (x n) h * positionProjection Ω -
          positionProjection Ω * threeWeightReference ((a n).symbol.operator volume)
            ((x n).symbol.operator volume) (h.symbol.operator volume)) *
              relativeResolvent (α • ∑ m ∈ s, threeWeightReference
                ((a m).symbol.operator volume) ((x m).symbol.operator volume)
                  (h.symbol.operator volume))) ≤ B * Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [sourceFiniteHSProducts, Matrix.cons_val, hG] using
      And.intro ((he n hn).hilbertSchmidt 0) ((he n hn).hilbertSchmidt_le 0)
  have h₂ (n : ι) (hn : n ∈ s) : IsHilbertSchmidt ((1 + f.symbol.operator volume) *
      sourceThreeWeightNumerator Ω hτ (a n) (x n) h * (1 - positionProjection Ω)) ∧
      hilbertSchmidtNorm ((1 + f.symbol.operator volume) *
        sourceThreeWeightNumerator Ω hτ (a n) (x n) h * (1 - positionProjection Ω)) ≤
          B * Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [sourceFiniteHSProducts, Matrix.cons_val, positionComplement, hone] using
      And.intro ((he n hn).hilbertSchmidt 2) ((he n hn).hilbertSchmidt_le 2)
  have hh := relativeResolvent_finiteSum_weighted_correction_uniform s
    (fun n => sourceThreeWeightNumerator Ω hτ (a n) (x n) h)
    (fun n => threeWeightReference ((a n).symbol.operator volume)
      ((x n).symbol.operator volume) (h.symbol.operator volume))
    (positionProjection Ω) (1 + f.symbol.operator volume) α hT hν hF hK hFi hR h₁ h₂
  dsimp only at hh ⊢
  rw [hG, add_sub_cancel_left] at hh
  exact ⟨hh.1, hh.2.trans_eq (by ring)⟩

set_option maxHeartbeats 1200000 in
theorem finiteSourceShared_weighted_trace_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t B K : ℝ}
    (s : Finset ι) (a x : ι → SupportedComplexSourceFactor ε t d)
    (h f v : SupportedComplexSourceFactor ε t d) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hmass : 0 ≤ relativeHeatMass Ω hfinite)
    (he : ∀ n ∈ s, SourceFiniteProductEstimates Ω hfinite hτ (a n) (x n) h f v B)
    (α : ℂ)
    (hT : IsUnit (1 - α • ∑ n ∈ s, sourceThreeWeightNumerator Ω hτ (a n) (x n) h))
    (hν : IsUnit (1 - α • ∑ n ∈ s, threeWeightReference
      ((a n).symbol.operator volume) ((x n).symbol.operator volume) (h.symbol.operator volume)))
    (hG : relativeResolvent (α • ∑ n ∈ s, threeWeightReference
      ((a n).symbol.operator volume) ((x n).symbol.operator volume) (h.symbol.operator volume)) =
        1 + v.symbol.operator volume)
    (hF : IsUnit (1 + f.symbol.operator volume))
    (hR : ‖Ring.inverse (1 + f.symbol.operator volume) *
      relativeResolvent (α • ∑ n ∈ s, sourceThreeWeightNumerator Ω hτ (a n) (x n) h) *
        Ring.inverse (1 + f.symbol.operator volume)‖ ≤ K) :
    let R := relativeResolvent
      (α • ∑ n ∈ s, sourceThreeWeightNumerator Ω hτ (a n) (x n) h)
    let P := positionProjection Ω
    IsTraceClass (R - 1 - P * v.symbol.operator volume * P) ∧
      operatorTrace (R - 1 - P * v.symbol.operator volume * P) =
        operatorTrace (R - 1) - (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, v.factor.value (physicalMomentum ξ) ∧
      ‖operatorTrace (R - 1 - P * v.symbol.operator volume * P)‖ ≤
        (‖α‖ * (s.card * B) + 2 * ‖α‖ ^ 2 * K * (s.card * B) ^ 2) *
          relativeHeatMass Ω hfinite := by
  let T := fun n => sourceThreeWeightNumerator Ω hτ (a n) (x n) h
  let ν := fun n => threeWeightReference ((a n).symbol.operator volume)
    ((x n).symbol.operator volume) (h.symbol.operator volume)
  let P := positionProjection Ω
  let Q := positionComplement Ω
  let F := 1 + f.symbol.operator volume
  let G := relativeResolvent (α • ∑ n ∈ s, ν n)
  let R := relativeResolvent (α • ∑ n ∈ s, T n)
  let A := fun n => F * (T n * P - P * ν n) * G
  let C := fun n => G * (P * T n - ν n * P) * F
  let D := fun n => F * T n * Q
  let E := fun n => Q * T n * F
  let L := fun n => G * P * (T n * P - P * ν n) * G * P
  let J := fun n => Q * T n * Q
  change G = 1 + v.symbol.operator volume at hG
  have hHS (n : ι) : sourceFiniteHSProducts Ω hτ (a n) (x n) h f v =
      ![A n, C n, D n, E n] := by
    unfold sourceFiniteHSProducts
    rw [← hG]
  have hTS (n : ι) : sourceFiniteTraceProducts Ω hτ (a n) (x n) h v =
      ![L n, J n] := by
    unfold sourceFiniteTraceProducts
    rw [← hG]
  have hGsub : G - 1 = v.symbol.operator volume := by
    rw [hG, add_sub_cancel_left]
  have hscalar := source_supported_scalar_trace Ω hfinite v
  have hscalarG : IsTraceClass (P * (G - 1) * P) := by
    rw [hGsub]
    exact hscalar.1
  have h₁ (n : ι) (hn : n ∈ s) : IsHilbertSchmidt (A n) := by
    simpa only [hHS, Matrix.cons_val] using (he n hn).hilbertSchmidt 0
  have h₂ (n : ι) (hn : n ∈ s) : IsHilbertSchmidt (C n) := by
    simpa only [hHS, Matrix.cons_val] using (he n hn).hilbertSchmidt 1
  have h₃ (n : ι) (hn : n ∈ s) : IsHilbertSchmidt (D n) := by
    simpa only [hHS, Matrix.cons_val] using (he n hn).hilbertSchmidt 2
  have h₄ (n : ι) (hn : n ∈ s) : IsHilbertSchmidt (E n) := by
    simpa only [hHS, Matrix.cons_val] using (he n hn).hilbertSchmidt 3
  have hlin (n : ι) (hn : n ∈ s) : IsTraceClass (L n) := by
    simpa only [hTS, Matrix.cons_val] using (he n hn).traceClass 0
  have hcomp (n : ι) (hn : n ∈ s) : IsTraceClass (J n) := by
    simpa only [hTS, Matrix.cons_val] using (he n hn).traceClass 1
  have hTC (n : ι) (_hn : n ∈ s) : IsTraceClass (T n) :=
    sourceThreeWeightNumerator_isTraceClass Ω hfinite hτ (a n) (x n) h
  have hone : ContinuousLinearMap.id ℂ (FreeL2 d) = (1 : FreeL2 d →L[ℂ] FreeL2 d) := by
    ext u
    rfl
  obtain ⟨hΔ, hb⟩ := relativeResolvent_finiteSum_weighted_trace_error s T ν P F α hTC
    hT hν (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hF hscalarG
    h₁ h₂ (by simpa only [D, Q, positionComplement, hone] using h₃)
    (by simpa only [E, Q, positionComplement, hone] using h₄) hlin
    (by simpa only [J, Q, positionComplement, hone] using hcomp)
  have hsum : (∑ n ∈ s, ‖operatorTrace (L n)‖) +
      ∑ n ∈ s, ‖operatorTrace (J n)‖ ≤ (s.card * B) * relativeHeatMass Ω hfinite := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ n ∈ s, B * relativeHeatMass Ω hfinite := by
        apply Finset.sum_le_sum
        intro n hn
        simpa only [hTS, Fin.sum_univ_two, Matrix.cons_val] using (he n hn).trace_sum
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hsumHS (i : Fin 4) :
      (∑ n ∈ s, hilbertSchmidtNorm (sourceFiniteHSProducts Ω hτ (a n) (x n) h f v i)) ≤
        (s.card * B) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    calc
      _ ≤ ∑ _n ∈ s, B * Real.sqrt (relativeHeatMass Ω hfinite) :=
        Finset.sum_le_sum (fun n hn => (he n hn).hilbertSchmidt_le i)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hSA := hsumHS 0
  have hSC := hsumHS 1
  have hSD := hsumHS 2
  have hSE := hsumHS 3
  simp only [hHS, Matrix.cons_val] at hSA hSC hSD hSE
  have hbase : 0 ≤ (s.card * B) * Real.sqrt (relativeHeatMass Ω hfinite) := by positivity
  have hprod : (∑ n ∈ s, hilbertSchmidtNorm (C n)) *
      (∑ n ∈ s, hilbertSchmidtNorm (A n)) +
      (∑ n ∈ s, hilbertSchmidtNorm (E n)) *
      (∑ n ∈ s, hilbertSchmidtNorm (D n)) ≤
        2 * ((s.card * B) ^ 2 * relativeHeatMass Ω hfinite) := by
    have hCA := mul_le_mul hSC hSA
      (Finset.sum_nonneg (fun _ _ => hilbertSchmidtNorm_nonneg _)) hbase
    have hED := mul_le_mul hSE hSD
      (Finset.sum_nonneg (fun _ _ => hilbertSchmidtNorm_nonneg _)) hbase
    have hsquare : ((s.card * B) * Real.sqrt (relativeHeatMass Ω hfinite)) ^ 2 =
        (s.card * B) ^ 2 * relativeHeatMass Ω hfinite := by
      rw [mul_pow, Real.sq_sqrt hmass]
    nlinarith only [hCA, hED, hsquare]
  have hprod0 : 0 ≤ (∑ n ∈ s, hilbertSchmidtNorm (C n)) *
      (∑ n ∈ s, hilbertSchmidtNorm (A n)) +
      (∑ n ∈ s, hilbertSchmidtNorm (E n)) *
      (∑ n ∈ s, hilbertSchmidtNorm (D n)) :=
    add_nonneg
      (mul_nonneg (Finset.sum_nonneg (fun _ _ => hilbertSchmidtNorm_nonneg _))
        (Finset.sum_nonneg (fun _ _ => hilbertSchmidtNorm_nonneg _)))
      (mul_nonneg (Finset.sum_nonneg (fun _ _ => hilbertSchmidtNorm_nonneg _))
        (Finset.sum_nonneg (fun _ _ => hilbertSchmidtNorm_nonneg _)))
  change IsTraceClass (R - 1 - P * (G - 1) * P) at hΔ
  rw [hGsub] at hΔ
  refine ⟨hΔ, ?_, ?_⟩
  · rw [operatorTrace_sub_traceClass
      (relativeResolvent_sub_one_isTraceClass ((IsTraceClass.finset_sum s T hTC).smul α) hT)
        hscalar.1, hscalar.2]
  · change ‖operatorTrace (R - 1 - P * (G - 1) * P)‖ ≤ _ at hb
    rw [hGsub] at hb
    apply hb.trans
    change _ ≤ _ at hb
    calc
      _ ≤ ‖α‖ * ((s.card * B) * relativeHeatMass Ω hfinite) +
          (‖α‖ ^ 2 * K) * (2 * ((s.card * B) ^ 2 * relativeHeatMass Ω hfinite)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
        simpa only [A, C, D, E, Q, positionComplement, hone] using
          mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg ‖α‖))
            hprod hprod0 (mul_nonneg (sq_nonneg ‖α‖) hK)
      _ = _ := by ring

end HighDimensionalNeumannPolya
