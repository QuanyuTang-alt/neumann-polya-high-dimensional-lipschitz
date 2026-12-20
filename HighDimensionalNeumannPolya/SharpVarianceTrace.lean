module

public import HighDimensionalNeumannPolya.SharpOperators
public import HighDimensionalNeumannPolya.GramTrace
public import HighDimensionalNeumannPolya.WaveLinearTrace
public import HighDimensionalNeumannPolya.PositionMultiplierTrace

/-!
Exact trace identities for the sharp numerator. Cyclic permutations
below use either a trace class factor or two Hilbert–Schmidt factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem operatorTrace_sharpC_mul (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    operatorTrace (sharpC Ω * A) =
      operatorTrace (positionProjection Ω * sharpK d * A * (sharpK d * positionProjection Ω)) := by
  have heq : sharpC Ω =
      (sharpK d * positionProjection Ω) * (positionProjection Ω * sharpK d) := by
    rw [sharpC, ← mul_assoc, mul_assoc (sharpK d) (positionProjection Ω) (positionProjection Ω),
      positionProjection_idempotent]
  have hs : IsHilbertSchmidt (positionProjection Ω * sharpK d * A) :=
    (positionProjection_sharpK_hs Ω hfinite).comp_right A
  rw [heq, mul_assoc, operatorTrace_hilbertSchmidt_mul_cyclic
    (sharpK_positionProjection_hs Ω hfinite) hs]

theorem sharpX_symbol_integrable (d : ℕ) :
    Integrable (fun ξ => ‖(shellPositiveSymbol (d := d) 0).symbol ξ‖ ^ 2) := by
  simpa only [shellPositiveSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    positiveShell] using integrable_positiveShell_sq d 0

theorem sharpX_positionProjection_hs (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    IsHilbertSchmidt (sharpX d * positionProjection Ω) :=
  positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite (shellPositiveSymbol 0)
    (sharpX_symbol_integrable d)

theorem operatorTrace_sharpC_mul_sharpX (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    operatorTrace (sharpC Ω * sharpX d) =
      ((domainVolume (Ω : Set (Point d)) * ∫ ξ, positiveShell d 0 ξ ^ 2 : ℝ) : ℂ) := by
  rw [operatorTrace_sharpC_mul Ω hfinite]
  have heq : positionProjection Ω * sharpK d * sharpX d * (sharpK d * positionProjection Ω) =
      (sharpX d * positionProjection Ω).adjoint * (sharpX d * positionProjection Ω) := by
    rw [sharp_adjoint_mul, (sharpX_selfAdjoint d).adjoint_eq,
      (positionProjection_selfAdjoint Ω).adjoint_eq, sharpX_eq_mul]
    simp only [mul_assoc]
  rw [heq]
  have h := (positionMultiplier_pairing_trace Ω hfinite (shellPositiveSymbol 0)
    (shellPositiveSymbol 0) (sharpX_symbol_integrable d) (sharpX_symbol_integrable d)).2
  simpa only [sharpX, shellPositiveSymbol, Complex.conj_ofReal, positiveShell, Complex.ofReal_mul,
    ← integral_complex_ofReal, Complex.ofReal_pow, sq] using h

theorem operatorTrace_sharp_variance (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    operatorTrace (sharpZ Ω) -
        ((domainVolume (Ω : Set (Point d)) * ∫ ξ, positiveShell d 0 ξ ^ 2 : ℝ) : ℂ) =
      operatorTrace (sharpC Ω * (sharpX d - sharpC Ω)) := by
  have hc := sharpC_isTraceClass Ω hfinite
  have hx : IsTraceClass (sharpX d * sharpC Ω) := hc.comp_left _
  have hy : IsTraceClass (sharpC Ω * sharpX d) := hc.comp_right _
  have hs : IsTraceClass (sharpC Ω * sharpC Ω) := hc.comp_right _
  have htr : operatorTrace (sharpX d * sharpC Ω) =
      operatorTrace (sharpC Ω * sharpX d) := operatorTrace_cyclic hc _
  have hd := momentumDoubleCommutator_trace_zero 0 hc
  rw [sharpZ_eq, operatorTrace_add ((hx.add hy).sub hs) hd.1, hd.2,
    operatorTrace_sub (hx.add hy) hs, operatorTrace_add hx hy,
    mul_sub, operatorTrace_sub hy hs, htr, operatorTrace_sharpC_mul_sharpX Ω hfinite]
  ring

set_option maxHeartbeats 600000 in
theorem operatorTrace_sharp_variance_eq_hs (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    operatorTrace (sharpC Ω * (sharpX d - sharpC Ω)) =
      ((hilbertSchmidtSq (positionComplement Ω * (sharpX d * positionProjection Ω))).toReal : ℂ) := by
  have hs : IsHilbertSchmidt (positionComplement Ω * (sharpX d * positionProjection Ω)) :=
    (sharpX_positionProjection_hs Ω hfinite).comp_left _
  have h := operatorTrace_adjoint_comp_self hs
  rw [← ContinuousLinearMap.mul_def] at h
  rw [operatorTrace_sharpC_mul Ω hfinite, ← h]
  apply congrArg operatorTrace
  rw [sharp_adjoint_mul, sharp_adjoint_mul, (positionComplement_selfAdjoint Ω).adjoint_eq,
    (sharpX_selfAdjoint d).adjoint_eq, (positionProjection_selfAdjoint Ω).adjoint_eq,
    mul_assoc (positionProjection Ω * sharpX d) (positionComplement Ω),
    ← mul_assoc (positionComplement Ω) (positionComplement Ω), positionComplement_idempotent]
  have hcomp : positionComplement Ω = 1 - positionProjection Ω := rfl
  rw [hcomp, sharpC, sharpX_eq_mul]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]

end HighDimensionalNeumannPolya
