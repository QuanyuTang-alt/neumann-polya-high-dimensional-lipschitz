module

public import HighDimensionalNeumannPolya.LocalizedMultiplierTrace

/-!
The smooth compressed trace expansion for the actual manuscript blocks.
Every Hilbert--Schmidt and trace-class hypothesis is proved from the
domain, shell root and smooth test. No linear trace-size estimate is
assumed here.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem smoothCompressedLinear_isTraceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J)
    (hAJ : IsHilbertSchmidt (A * J)) (hE : IsHilbertSchmidt E) :
    IsTraceClass (J * cfc (fun z : ℂ => deriv f z.re) A * E * J) := by
  rw [← operatorFourierFirst_eq_smooth_derivative hf hcomp hf' hA,
    ← compressedFourierFirst_operator (smoothTestFourierWeight_integrable hf hcomp) hA
      (hilbertSchmidt_mul_projection_left hA hJ hAJ) hE]
  exact (compressedFourierFirst (smoothTestFourierWeight hf hcomp) A E J
    (hilbertSchmidt_mul_projection_left hA hJ hAJ) hE).traceClass

variable {d : ℕ}

def smoothInsideLinearTerm (Ω : Opens (Point d)) (f : ℝ → ℂ)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  positionProjection Ω *
    cfc (fun z : ℂ => deriv f z.re) (edgeShellMultiplier h hk t .numerator) *
      positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω

theorem shellSmoothLinear_traces (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf' : deriv f 0 = 0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (smoothInsideLinearTerm Ω f h hk t) ∧
    IsTraceClass (smoothCrossLinearTerm Ω f h hk t) ∧
    operatorTrace (positionBlockProjection Ω *
      cfc (fun z : ℂ => deriv f z.re) (shellBlockFree h hk t) *
        shellBlockPerturbation Ω h hk t * positionBlockProjection Ω) =
      operatorTrace (smoothInsideLinearTerm Ω f h hk t) -
        operatorTrace (smoothCrossLinearTerm Ω f h hk t) := by
  obtain ⟨b, L, hb, hLip⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  have hg := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hcross := shellCrossLinearTerm_isTraceClass Ω hfinite hpos hd hg.measurable b hb
    L.coe_nonneg hLip h hk ht ht1
  have hE := shellBlockPerturbation_isHilbertSchmidt Ω hfinite hpos hd h hk hroot ht ht1
  have hlinear := smoothCompressedLinear_isTraceClass hf hcomp hf'
    (shellBlockFree_selfAdjoint h hk t) (positionBlockProjection_selfAdjoint Ω)
    (shellBlockFree_mul_projection_isHilbertSchmidt Ω hfinite h hk t) hE
  have hB := hlinear
  rw [shellBlockLinear_compressed_operator Ω hg hf' b hb h hk t] at hB
  have hdiff := blockUpper_first_isTraceClass _ _ hB
  have hinside : IsTraceClass (positionProjection Ω *
      (shellTestSymbol (deriv f) hg.measurable b hb h hk t).operator volume *
        positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω) := by
    simpa only [sub_add_cancel] using hdiff.add hcross
  have htrace := shellBlockLinear_compressed_trace Ω hg hf' b hb h hk t hinside hcross hlinear
  have he₁ : smoothInsideLinearTerm Ω f h hk t =
      positionProjection Ω * (shellTestSymbol (deriv f) hg.measurable b hb h hk t).operator volume *
        positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω := by
    rw [smoothInsideLinearTerm, shellTestSymbol_cfc hg b hb]
  have he₂ := smoothCrossLinearTerm_eq Ω hf b hb h hk t
  rw [he₁, he₂]
  exact ⟨hinside, hcross, htrace⟩

theorem actualSmoothTraceExpansion (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let J := positionBlockProjection Ω
    let G := shellBlockNumerator Ω h hk t
    let A := shellBlockFree h hk t
    IsTraceClass (J * (cfc (fun z : ℂ => f z.re) G - cfc (fun z : ℂ => f z.re) A) * J) ∧
    operatorTrace (J * (cfc (fun z : ℂ => f z.re) G - cfc (fun z : ℂ => f z.re) A) * J) =
      operatorTrace (smoothInsideLinearTerm Ω f h hk t) -
        operatorTrace (smoothCrossLinearTerm Ω f h hk t) +
        TraceOperator.trace (shellWaveCorrection Ω hfinite hpos hd h hk hroot t ht ht1
          (smoothTestFourierWeight hf hcomp)) +
        operatorTrace (J *
          (shellWaveRemainder Ω hfinite hpos hd h hk hroot t ht ht1
            (smoothTestFourierWeight hf hcomp)).operator * J) := by
  dsimp only
  have hA := shellBlockFree_selfAdjoint (d := d) h hk t
  have hSAE := shellBlockPerturbation_selfAdjoint Ω h hk t
  have hJ := positionBlockProjection_selfAdjoint Ω
  have hAJ := shellBlockFree_mul_projection_isHilbertSchmidt Ω hfinite h hk t
  have hE := shellBlockPerturbation_isHilbertSchmidt Ω hfinite hpos hd h hk hroot ht ht1
  have hC := shellBlockFreeCommutator_isHilbertSchmidt Ω hfinite hpos hd h hk ht ht1
  have he : shellBlockFree h hk t + shellBlockPerturbation Ω h hk t =
      shellBlockNumerator Ω h hk t := by rw [shellBlockPerturbation]; abel
  have hclass := smoothTest_compressed_difference_isTraceClass hf hcomp hf₀ hf' hA hSAE hJ hAJ hE
  have htrace := operatorTrace_smoothTest_compressed hf hcomp hf₀ hf' hA hSAE hJ
    (positionBlockProjection_idempotent Ω) hAJ hE hC
  rw [he] at hclass htrace
  rw [(shellSmoothLinear_traces Ω hfinite hpos hd hf hcomp hf' h hk hroot ht ht1).2.2] at htrace
  exact ⟨hclass, htrace⟩

end HighDimensionalNeumannPolya
