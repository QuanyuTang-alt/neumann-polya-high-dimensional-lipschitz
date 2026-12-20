module

public import HighDimensionalNeumannPolya.SignedSourceParameterMajorant

/-!
The six complete source products with an explicit tenth-order pole.
The dimension threshold precedes all angular and boundary parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

structure SourceFiniteProductEstimates (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a x h f v : SupportedComplexSourceFactor ε t d)
    (B : ℝ) : Prop where
  hilbertSchmidt : ∀ i, IsHilbertSchmidt (sourceFiniteHSProducts Ω hτ a x h f v i)
  traceClass : ∀ i, IsTraceClass (sourceFiniteTraceProducts Ω hτ a x h v i)
  hilbertSchmidt_sum : (∑ i, hilbertSchmidtNorm (sourceFiniteHSProducts Ω hτ a x h f v i)) ≤
    B * Real.sqrt (relativeHeatMass Ω hfinite)
  trace_sum : (∑ i, ‖operatorTrace (sourceFiniteTraceProducts Ω hτ a x h v i)‖) ≤
    B * relativeHeatMass Ω hfinite

set_option maxHeartbeats 800000 in
theorem uniform_controlledSigned_parameter_estimates (ε : ℝ≥0) {a η D k Λ₀ T : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hD : 0 ≤ D) (hk : 0 < k) (hΛ₀ : 0 < Λ₀)
    (hT : 0 ≤ T) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ M u : ℝ, ∀ hM : 0 ≤ M, 0 < u → u ≤ 1 →
            ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
              ∀ hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                ∀ J : ComplexSourceFactor ε t d, J.degree ≤ 2 →
                  J.bound ≤ signedSourceInverseRootBudget η D →
                    ∀ v : SupportedComplexSourceFactor ε t d, v.factor.degree ≤ 12 →
                      v.factor.bound ≤
                        signedScalarRelativeControlConstant ε a ha M η D (k * u) Λ₀ + 1 →
                        ∀ s w : Finset (Fin d), PhysicalBandSupported s b →
                          ComplexPhysicalBandSupported w v.factor.value →
                            ∀ j : ℕ, j ≤ s.card → j ≤ w.card →
                              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                SourceFiniteProductEstimates Ω hfinite hτ
                                  (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                  (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                  (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) v
                                  (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 *
                                    Real.exp (-sourceColumnWordRate ε * (j : ℝ))) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_three_weight_polynomial_bounds ε hT 12
  let A := signedSourceCommonConstant ε ha η D k Λ₀
  have hA : 0 ≤ A := zero_le_one.trans
    (signedSourceCommonConstant_bounds ε ha hη hD hk hΛ₀).1
  refine ⟨Q * A ^ 5, mul_nonneg hQ (pow_nonneg hA 5), d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t ht htT M u hM hu hu1 b hb hv hd J hJd hJb
    v hvd hvb s w hbs hvw j hjs hjw τ hτ
  obtain ⟨hC, haC, hxC, hhC, hfC, hvC⟩ :=
    controlledSigned_parameter_bounds ε ha hη hD hk hΛ₀ hM hu hu1 t b hb hv hd J hJb
  have had : (controlledSignedEndpoint ε ha t b hM hb hv hd J).factor.degree ≤ 12 := by
    change 1 + 0 + J.degree ≤ 12
    omega
  have hxd : (controlledSignedXEndpoint ε ha t b hM hb hv hd J).factor.degree ≤ 12 := by
    change 1 + (1 + 0 + J.degree) ≤ 12
    omega
  have hhd : (controlledSignedH (d := d) ε ha t).factor.degree ≤ 12 := by norm_num [controlledSignedH, physicalSourceHFactor, ComplexSourceFactor.ofReal]
  have hfd : (controlledSignedWeightPart (d := d) ε t).factor.degree ≤ 12 := by norm_num [controlledSignedWeightPart, physicalSourceWeightPartFactor, ComplexSourceFactor.ofReal]
  obtain ⟨hhs, htc, hhsb, htcb⟩ := h₀ d hdim
    (A * signedSourceParameterWeight M u) hC Ω hfinite hpos t ht htT
    (controlledSignedEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) v
    had hxd hhd hfd hvd haC hxC hhC hfC (hvb.trans hvC) s w
    (controlledSignedEndpoint_band ε ha t b hM hb hv hd J hbs) hvw j hjs hjw τ hτ
  have he : Q * (A * signedSourceParameterWeight M u) ^ 5 =
      (Q * A ^ 5) * (1 + M) ^ 10 * u⁻¹ ^ 10 := by
    unfold signedSourceParameterWeight
    ring
  rw [he] at hhsb htcb
  exact ⟨hhs, htc, hhsb, htcb⟩

end HighDimensionalNeumannPolya
