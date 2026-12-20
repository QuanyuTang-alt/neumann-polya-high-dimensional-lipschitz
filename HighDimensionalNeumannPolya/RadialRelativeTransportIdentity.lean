module

public import HighDimensionalNeumannPolya.SourceRadialEndpointExpansion
public import HighDimensionalNeumannPolya.FreeRadialShiftDifferentiation

/-!
Exact radial transport for genuine source traces minus their free
Lebesgue integrals. The error is the explicit radial and displacement
correction, with the matching free correction subtracted.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem freeRadialDotCoordinate_sum (v : ℝ) (as : List SourceRadialLetter) (ξ : Point d) :
    (∑ j : Fin d, freeRadialDotCoordinate v as j ξ) =
      (↑((d : ℝ) / 2 + v) : ℂ) * scalarRadialShiftVariation v as ξ -
        (shellX d v ξ : ℂ) * scalarRadialShiftVariation v as ξ := by
  have hn : (∑ j : Fin d, (physicalMomentum ξ j : ℂ) ^ 2) =
      (↑(‖physicalMomentum ξ‖ ^ 2) : ℂ) := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum]
    congr 1
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  simp only [freeRadialDotCoordinate, ← mul_assoc, ← pow_two, ← Finset.sum_mul, hn]
  change (↑(‖physicalMomentum ξ‖ ^ 2) : ℂ) * scalarRadialShiftVariation v as ξ =
    (↑((d : ℝ) / 2 + v) : ℂ) * scalarRadialShiftVariation v as ξ -
      (((d : ℝ) / 2 + v - ‖physicalMomentum ξ‖ ^ 2 : ℝ) : ℂ) *
        scalarRadialShiftVariation v as ξ
  rw [Complex.ofReal_sub]
  ring

theorem scalarRadialArgumentShiftVariation_integrable (v : ℝ)
    (as : List SourceRadialLetter) :
    Integrable (fun ξ : Point d =>
      (shellX d v ξ : ℂ) * scalarRadialShiftVariation v as ξ) volume := by
  have hsum : Integrable (fun ξ : Point d => ∑ j : Fin d,
      freeRadialDotCoordinate v as j ξ) volume :=
    integrable_finsetSum _ (fun j _ => freeRadialDotCoordinate_integrable v as j)
  have h := ((scalarRadialDerivativeWeight (d := d) v as).integrable.const_mul
    (↑((d : ℝ) / 2 + v) : ℂ)).sub hsum
  apply h.congr
  exact Filter.Eventually.of_forall fun ξ => by
    change (↑((d : ℝ) / 2 + v) : ℂ) * scalarRadialShiftVariation v as ξ -
      (∑ j : Fin d, freeRadialDotCoordinate v as j ξ) =
        (shellX d v ξ : ℂ) * scalarRadialShiftVariation v as ξ
    rw [freeRadialDotCoordinate_sum]
    ring

def sourceRadialFreeTransportCorrection (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) : ℂ :=
  2 * sourceRadialFreeCoefficient Ω (a :: as) *
    ∫ ξ : Point d, (shellX d v ξ : ℂ) * scalarRadialShiftVariation v (a :: as) ξ

theorem sourceRadialFree_transport_identity (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    (d : ℂ) * sourceRadialFreeTrace Ω v a as =
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) * sourceRadialFreeShiftTrace Ω v a as -
        sourceRadialFreeTransportCorrection Ω v a as := by
  have hsum :
      (∑ j : Fin d, ∫ ξ : Point d, freeRadialDotCoordinate v (a :: as) j ξ) =
        (↑((d : ℝ) / 2 + v) : ℂ) *
            (∫ ξ : Point d, scalarRadialShiftVariation v (a :: as) ξ) -
          (∫ ξ : Point d, (shellX d v ξ : ℂ) *
            scalarRadialShiftVariation v (a :: as) ξ) := by
    rw [← integral_finsetSum _ (fun j _ => freeRadialDotCoordinate_integrable v (a :: as) j)]
    simp_rw [freeRadialDotCoordinate_sum]
    have hi : Integrable (fun ξ : Point d => scalarRadialShiftVariation v (a :: as) ξ) volume :=
      (scalarRadialDerivativeWeight (d := d) v (a :: as)).integrable
    rw [integral_sub (hi.const_mul (↑((d : ℝ) / 2 + v) : ℂ))
      (scalarRadialArgumentShiftVariation_integrable v (a :: as)), integral_const_mul]
  rw [sourceRadialFreeTrace_dimension_integrationByParts]
  unfold sourceRadialFreeDotTrace sourceRadialFreeShiftTrace sourceRadialFreeTransportCorrection
  rw [← Finset.mul_sum, hsum]
  ring

theorem sourceRadialTransportCorrection_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter)
    (ha : v + a.weight.radius ≤ t)
    (hs : ∀ q ∈ b :: as, v + q.weight.derivative.radius ≤ t) :
    IsTraceClass (sourceRadialTransportCorrection Ω v t τ hτ a (b :: as)) := by
  have hdots := (operatorTrace_fintype_sum
    (sourceRadialDotCoordinate Ω v τ hτ a (b :: as))
    (fun j => sourceRadialDotCoordinate_isTraceClass Ω hfinite v hτ a b as j)).1
  have hshift := (hasDerivAt_sourceRadialWord_trace Ω hfinite v hτ a b as).1
  have he := sourceRadial_transport_operator_identity Ω hτ a (b :: as) ha hs
  have hclass := (hshift.smul (2 * (↑((d : ℝ) / 2 + v) : ℂ))).sub
    (hdots.smul (2 : ℂ))
  have hcorr :
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) •
          sourceRadialShiftVariation Ω v τ hτ (a :: b :: as) -
        (2 : ℂ) • (∑ j : Fin d, sourceRadialDotCoordinate Ω v τ hτ a (b :: as) j) =
      sourceRadialTransportCorrection Ω v t τ hτ a (b :: as) := by
    rw [he]
    abel
  rwa [hcorr] at hclass

theorem sourceRadial_transport_trace_identity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter)
    (ha : v + a.weight.radius ≤ t)
    (hs : ∀ q ∈ b :: as, v + q.weight.derivative.radius ≤ t) :
    (d : ℂ) * operatorTrace (sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) =
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) *
          operatorTrace (sourceRadialShiftVariation Ω v τ hτ (a :: b :: as)) -
        operatorTrace (sourceRadialTransportCorrection Ω v t τ hτ a (b :: as)) := by
  have hdots := operatorTrace_fintype_sum
    (sourceRadialDotCoordinate Ω v τ hτ a (b :: as))
    (fun j => sourceRadialDotCoordinate_isTraceClass Ω hfinite v hτ a b as j)
  have hshift := (hasDerivAt_sourceRadialWord_trace Ω hfinite v hτ a b as).1
  have hcorr := sourceRadialTransportCorrection_isTraceClass Ω hfinite hτ a b as ha hs
  have h := congrArg operatorTrace
    (sourceRadial_transport_operator_identity Ω hτ a (b :: as) ha hs)
  rw [operatorTrace_smul hdots.1, hdots.2,
    operatorTrace_sub (hshift.smul _) hcorr, operatorTrace_smul hshift] at h
  rw [sourceRadial_dimension_integrationByParts Ω hfinite v hτ a b as]
  exact h

def sourceRadialRelativeTransportCorrection (Ω : Opens (Point d)) (v t : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceRadialLetter)
    (as : List SourceRadialLetter) : ℂ :=
  operatorTrace (sourceRadialTransportCorrection Ω v t τ hτ a (b :: as)) -
    sourceRadialFreeTransportCorrection Ω v a (b :: as)

theorem sourceRadialRelative_transport_identity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter)
    (ha : v + a.weight.radius ≤ t)
    (hs : ∀ q ∈ b :: as, v + q.weight.derivative.radius ≤ t) :
    (d : ℂ) * sourceRadialRelativeTrace Ω v τ hτ a b as =
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) *
          sourceRadialRelativeShiftTrace Ω v τ hτ a b as -
        sourceRadialRelativeTransportCorrection Ω v t τ hτ a b as := by
  unfold sourceRadialRelativeTrace sourceRadialRelativeShiftTrace
    sourceRadialRelativeTransportCorrection
  rw [mul_sub, sourceRadial_transport_trace_identity Ω hfinite hτ a b as ha hs,
    sourceRadialFree_transport_identity]
  ring

theorem sourceRadialRelative_derivative_error_identity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter)
    (ha : v + a.weight.radius ≤ t)
    (hs : ∀ q ∈ b :: as, v + q.weight.derivative.radius ≤ t) :
    (2 * (↑((d : ℝ) / 2 + v) : ℂ)) *
        (sourceRadialRelativeShiftTrace Ω v τ hτ a b as -
          sourceRadialRelativeTrace Ω v τ hτ a b as) =
      sourceRadialRelativeTransportCorrection Ω v t τ hτ a b as -
        (2 * (v : ℂ)) * sourceRadialRelativeTrace Ω v τ hτ a b as := by
  have h := sourceRadialRelative_transport_identity Ω hfinite hτ a b as ha hs
  have hc : 2 * (↑((d : ℝ) / 2 + v) : ℂ) = (d : ℂ) + 2 * (v : ℂ) := by
    push_cast
    ring
  rw [hc] at h ⊢
  linear_combination -h

end HighDimensionalNeumannPolya
