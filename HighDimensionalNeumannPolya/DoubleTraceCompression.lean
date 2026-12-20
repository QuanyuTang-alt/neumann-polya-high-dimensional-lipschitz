module

public import HighDimensionalNeumannPolya.KernelProductTrace

/-!
Cyclic reduction of the actual inside double-commutator trace.
The discarded term is a genuine two-Hilbert--Schmidt product.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def doubleCompressionError (P F L : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 - P) * F * P * L

theorem projection_double_error_factorization {A : Type*} [Ring A]
    (P F L : A) (hP : P * P = P) :
    (1 - P) * F * P * L = ((1 - P) * (F * P - P * F)) * L := by
  have hPP (X : A) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  noncomm_ring
  simp only [hPP]
  abel

theorem doubleCompressionError_isTraceClass {P F L : H →L[ℂ] H}
    (hP : P * P = P) (hF : IsHilbertSchmidt (F * P - P * F))
    (hL : IsHilbertSchmidt L) :
    IsTraceClass (doubleCompressionError P F L) := by
  rw [doubleCompressionError, projection_double_error_factorization P F L hP]
  exact hilbertSchmidt_mul_isTraceClass (hF.comp_left (1 - P)) hL

theorem doubleCompressionError_trace_norm_le {P F L : H →L[ℂ] H}
    (hP : P * P = P) (hnQ : ‖1 - P‖ ≤ 1)
    (hF : IsHilbertSchmidt (F * P - P * F)) (hL : IsHilbertSchmidt L) :
    ‖operatorTrace (doubleCompressionError P F L)‖ ≤
      hilbertSchmidtNorm (F * P - P * F) * hilbertSchmidtNorm L := by
  apply (norm_operatorTrace_le_traceNorm
    (doubleCompressionError_isTraceClass hP hF hL)).trans
  rw [doubleCompressionError, projection_double_error_factorization P F L hP]
  exact (traceNorm_hilbertSchmidt_mul_le (hF.comp_left (1 - P)) hL).trans
    (mul_le_mul_of_nonneg_right (hilbertSchmidtNorm_mul_contraction_left hF hnQ)
      (hilbertSchmidtNorm_nonneg L))

theorem operatorTrace_double_compression {P F L : H →L[ℂ] H}
    (hP : P * P = P) (hFP : IsHilbertSchmidt (F * P))
    (hL : IsHilbertSchmidt L) :
    IsTraceClass (P * F * P * L * P) ∧
    operatorTrace (P * F * P * L * P) =
      operatorTrace (F * P * L) - operatorTrace (doubleCompressionError P F L) := by
  have hmain := hilbertSchmidt_mul_isTraceClass hFP hL
  have hins : IsTraceClass (P * F * P * L) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hmain.comp_left P
  have herr : IsTraceClass (doubleCompressionError P F L) := by
    change IsTraceClass ((1 - P).comp (F * P * L))
    exact hmain.comp_left (1 - P)
  have he : F * P * L = P * F * P * L + doubleCompressionError P F L := by
    simp only [doubleCompressionError, sub_mul, one_mul]
    abel
  have ht := operatorTrace_projection_sandwich hP (show
    IsTraceClass (P * (F * P * L)) by simpa only [mul_assoc] using hins)
  refine ⟨hins.comp_right P, ?_⟩
  have ht' : operatorTrace (P * F * P * L * P) =
      operatorTrace (P * F * P * L) := by simpa only [mul_assoc] using ht
  rw [ht', he, operatorTrace_add hins herr]
  abel

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellInsideDoubleCompressionError (Ω : Opens (Point d))
    (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  doubleCompressionError (positionProjection Ω)
    ((shellTestSymbol g hg b hb h hk t).operator volume)
    (weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t)

theorem shellInsideDoubleCompressionError_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideDoubleCompressionError Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideDoubleCompressionError Ω g hg b hb h hk t)‖ ≤
      L * Real.sqrt (shellNumeratorCommutatorHeatConstant C) *
        Real.sqrt (midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2) *
          relativeHeatMass Ω hfinite := by
  let F : FreeL2 d →L[ℂ] FreeL2 d :=
    (shellTestSymbol g hg b hb h hk t).operator volume
  let D := weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t
  let A := shellNumeratorCommutatorHeatConstant C
  let K := midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2
  let B := relativeHeatMass Ω hfinite
  have hA : 0 ≤ A := shellNumeratorCommutatorHeatConstant_nonneg C
  have hK : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg (midpointConstant_pos 2).le
      (Real.exp_pos 1).le) (midpointHeatConstant_pos 2).le
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hFbound : hilbertSchmidtSq (F * positionProjection Ω - positionProjection Ω * F) ≤
      ENNReal.ofReal (L ^ 2 * A * B) :=
    shellTestSymbol_commutator_heat_le Ω hfinite hpos hd hg b hb hL hLip h hk ht ht1
  have hDbound : hilbertSchmidtSq D ≤ ENNReal.ofReal (K * B) := by
    simpa only [K, B, relativeHeatMass, mul_assoc] using
      weightedShellDoubleCommutator_heat_le Ω hfinite hpos h hk hroot hd ht ht1
  have hFhs := hFbound.trans_lt ENNReal.ofReal_lt_top
  have hDhs := hDbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨doubleCompressionError_isTraceClass (positionProjection_idempotent Ω)
    hFhs hDhs, ?_⟩
  apply (doubleCompressionError_trace_norm_le (positionProjection_idempotent Ω)
    (norm_positionComplement_le Ω) hFhs hDhs).trans
  have hFn := hilbertSchmidtNorm_le_sqrt_product (mul_nonneg (sq_nonneg L) hA)
    (hilbertSchmidtNorm_sq_le_of_bound (by positivity) hFbound)
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hFn
  have hDn := hilbertSchmidtNorm_le_sqrt_product hK
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hK hB) hDbound)
  calc
    _ ≤ (L * Real.sqrt A * Real.sqrt B) * (Real.sqrt K * Real.sqrt B) :=
      mul_le_mul hFn hDn (hilbertSchmidtNorm_nonneg _) (by positivity)
    _ = _ := by
      change (L * Real.sqrt A * Real.sqrt B) * (Real.sqrt K * Real.sqrt B) =
        L * Real.sqrt A * Real.sqrt K * B
      ring_nf
      rw [Real.sq_sqrt hB]
      ring

theorem shellInsideDoubleLinearTerm_trace_reduction
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₀ : g 0 = 0)
    (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideDoubleLinearTerm Ω g hg b hb h hk t) ∧
    operatorTrace (shellInsideDoubleLinearTerm Ω g hg b hb h hk t) =
      operatorTrace ((shellTestSymbol g hg b hb h hk t).operator volume *
        positionProjection Ω *
          weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) -
        operatorTrace (shellInsideDoubleCompressionError Ω g hg b hb h hk t) := by
  exact operatorTrace_double_compression (positionProjection_idempotent Ω)
    (positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite _
      (shellTestSymbol_norm_sq_integrable hg hg₀ b hb h hk t))
    ((weightedShellDoubleCommutator_heat_le Ω hfinite hpos h hk hroot hd ht ht1).trans_lt
      ENNReal.ofReal_lt_top)

end HighDimensionalNeumannPolya
