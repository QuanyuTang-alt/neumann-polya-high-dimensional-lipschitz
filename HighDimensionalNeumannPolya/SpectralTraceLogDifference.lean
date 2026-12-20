module

public import HighDimensionalNeumannPolya.CompactParameterIntegrability
public import HighDimensionalNeumannPolya.SourcePrincipalLogIntegral

/-!
The quantum trace logarithm minus the classical scalar logarithm
equals the integral of their resolvent-trace differences.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {d : ℕ}

def quantumSpectralLogKernel (A : TraceOperator H H) (Λ s : ℝ) : ℂ :=
  operatorTrace (relativeResolvent ((s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator)) *
    ((Λ⁻¹ : ℂ) • A.operator))

def scalarSpectralLogKernel (ν : Point d → ℂ) (Λ s : ℝ) : ℂ :=
  ∫ ξ, ((Λ⁻¹ : ℂ) * ν ξ) * (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))⁻¹

def spectralTraceLogDifference (A : TraceOperator H H) (ν : Point d → ℂ) (V Λ : ℝ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog A Λ).operator -
    (V : ℂ) * ∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν ξ)

theorem quantumSpectralLogKernel_intervalIntegrable (A : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    IntervalIntegrable (quantumSpectralLogKernel A Λ) volume 0 1 := by
  have hc := (TraceOperator.trace (H := H)).continuous.comp_continuousOn
    (TraceOperator.continuousOn_logOneSubIntegrand ((Λ⁻¹ : ℂ) • A)
      (fun _ hs => scaled_resolvent_segment_isUnit A.operator hA hΛ hs.1))
  exact hc.intervalIntegrable_of_Icc (by norm_num)

theorem scalarSpectralLogKernel_intervalIntegrable {ν : Point d → ℂ} {K : Set (Point d)}
    (hν : Continuous ν) (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) {Λ : ℝ} (hΛ : 0 < Λ) :
    IntervalIntegrable (scalarSpectralLogKernel ν Λ) volume 0 1 := by
  apply compactScalar_resolventFrequency_intervalIntegrable (continuous_const.mul hν) hK
    (fun ξ hξ => by
      change (Λ⁻¹ : ℂ) * ν ξ = 0
      rw [hsupp ξ hξ, mul_zero])
  intro ξ
  rw [← Complex.ofReal_inv]
  exact noPositiveRealValue_smul (hpos ξ) (inv_pos.mpr hΛ)

theorem spectralTraceLogDifference_eq_integral (A : TraceOperator H H)
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν) (hK : IsCompact K)
    (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0) (hpos : ∀ ξ, NoPositiveRealValue (ν ξ))
    (V : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    spectralTraceLogDifference A ν V Λ =
      -∫ s : ℝ in 0..1,
        quantumSpectralLogKernel A Λ s - (V : ℂ) * scalarSpectralLogKernel ν Λ s := by
  have hscaled : ∀ ξ, NoPositiveRealValue ((Λ⁻¹ : ℂ) * ν ξ) := by
    intro ξ
    rw [← Complex.ofReal_inv]
    exact noPositiveRealValue_smul (hpos ξ) (inv_pos.mpr hΛ)
  have hcl := compactScalar_principalLog_integral_eq (continuous_const.mul hν) hK
    (fun ξ hξ => by
      change (Λ⁻¹ : ℂ) * ν ξ = 0
      rw [hsupp ξ hξ, mul_zero]) hscaled
  change (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν ξ)) =
    -∫ s : ℝ in 0..1, scalarSpectralLogKernel ν Λ s at hcl
  have hq := quantumSpectralLogKernel_intervalIntegrable A hΛ hA
  have hc := scalarSpectralLogKernel_intervalIntegrable hν hK hsupp hpos hΛ
  rw [spectralTraceLogDifference, TraceOperator.trace_spectralLog A hΛ hA, hcl,
    intervalIntegral.integral_sub hq (hc.const_mul (V : ℂ)),
    intervalIntegral.integral_const_mul]
  change -(∫ s : ℝ in 0..1, quantumSpectralLogKernel A Λ s) -
      (V : ℂ) * -(∫ s : ℝ in 0..1, scalarSpectralLogKernel ν Λ s) =
    -((∫ s : ℝ in 0..1, quantumSpectralLogKernel A Λ s) -
      (V : ℂ) * (∫ s : ℝ in 0..1, scalarSpectralLogKernel ν Λ s))
  ring

theorem spectralTraceLogDifference_norm_le (A : TraceOperator H H)
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν) (hK : IsCompact K)
    (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0) (hpos : ∀ ξ, NoPositiveRealValue (ν ξ))
    (V : ℝ) {Λ C : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator))
    (hb : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖quantumSpectralLogKernel A Λ s - (V : ℂ) * scalarSpectralLogKernel ν Λ s‖ ≤ C) :
    ‖spectralTraceLogDifference A ν V Λ‖ ≤ C := by
  rw [spectralTraceLogDifference_eq_integral A hν hK hsupp hpos V hΛ hA, norm_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => hb s
    ((uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs))
  simpa only [sub_zero, abs_one, mul_one] using h

end HighDimensionalNeumannPolya
